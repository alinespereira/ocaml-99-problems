(** OCaml 99 Problems — https://ocaml.org/exercises

    Cada problema fica em seu próprio submódulo ([P01], [P02], ..., [P61A],
    ...) para que nomes repetidos no site (por exemplo [encode] nos
    problemas 10, 11 e 13, ou [factors] nos problemas 35 e 36) não colidam.

    Os parâmetros começam com [_] apenas para não gerar warnings de variável
    não usada enquanto a função ainda é um esqueleto: ao implementar, renomeie
    à vontade.

    Observação sobre Core: com [open Core], o operador [=] é monomórfico
    (só para [int]). Para comparar valores de tipo ['a] use [Poly.equal]
    / [Poly.( = )], ou, ainda, [Poly.compare]. *)

open! Core

(* ------------------------------------------------------------------------ *)
(* Tipos compartilhados                                                     *)
(* ------------------------------------------------------------------------ *)

type 'a binary_tree =
  | Empty
  | Node of 'a * 'a binary_tree * 'a binary_tree

type 'a mult_tree = T of 'a * 'a mult_tree list

type 'a graph_term =
  { nodes : 'a list
  ; edges : ('a * 'a) list
  }

type 'a rle =
  | One of 'a
  | Many of int * 'a

let rle_incr rle =
  match rle with
  | One x -> Many (2, x)
  | Many (n, x) -> Many (n + 1, x)
;;

let rle_decr rle =
  match rle with
  | One x -> invalid_arg "rle_decr (One x)"
  | Many (2, x) -> One x
  | Many (n, x) -> Many (n - 1, x)
;;

(* ======================================================================== *)
(* Listas                                                                   *)
(* ======================================================================== *)

(** 1. Último elemento de uma lista. *)
module P01 = struct
  let rec last (list : 'a list) : 'a option =
    match list with
    | [] -> None
    | [ el ] -> Some el
    | _ :: tl -> last tl
  ;;
end

(** 2. Os dois últimos elementos de uma lista. *)
module P02 = struct
  let rec last_two (list : 'a list) : ('a * 'a) option =
    match list with
    | [] | [ _ ] -> None
    | [ x; y ] -> Some (x, y)
    | _ :: tl -> last_two tl
  ;;
end

(** 3. K-ésimo elemento (índice começando em 0). *)
module P03 = struct
  let rec at (k : int) (list : 'a list) : 'a option =
    match list, k with
    | _, _ when k < 0 -> None
    | [], _ -> None
    | hd :: _, 0 -> Some hd
    | _ :: tl, k -> at (k - 1) tl
  ;;
end

(** 4. Tamanho de uma lista (bônus: recursão de cauda). *)
module P04 = struct
  let rec length (list : 'a list) : int =
    match list with
    | [] -> 0
    | _ :: tl -> 1 + length tl
  ;;
end

(** 5. Inverter uma lista. *)
module P05 = struct
  let rev (list : 'a list) : 'a list =
    let rec go list acc =
      match list with
      | [] -> acc
      | hd :: tl -> go tl (hd :: acc)
    in
    go list []
  ;;
end

(** 6. Palíndromo. *)
module P06 = struct
  let is_palindrome (list : 'a list) : bool = Poly.equal list (P05.rev list)
end

(** 7. Achatar uma lista aninhada. *)
module P07 = struct
  type 'a node =
    | One of 'a
    | Many of 'a node list

  let flatten (list : 'a node list) : 'a list =
    let rec go list acc =
      match list with
      | [] -> acc
      | One x :: rest -> go rest (x :: acc)
      | Many xs :: rest -> go rest (go xs acc)
    in
    go list [] |> P05.rev
  ;;
end

(** 8. Eliminar duplicatas consecutivas. *)
module P08 = struct
  let compress (list : 'a list) : 'a list =
    let rec go list acc =
      match list, acc with
      | [], _ -> acc
      | hd :: tl, [] -> go tl [ hd ]
      | hdl :: tll, hda :: tla when Poly.equal hdl hda -> go tll acc
      | hdl :: tll, hda :: tla -> go tll (hdl :: acc)
    in
    go list [] |> P05.rev
  ;;
end

(** 9. Agrupar duplicatas consecutivas em sublistas. *)
module P09 = struct
  let pack (list : 'a list) : 'a list list =
    let rec go list pack acc =
      match list, pack with
      | [], [] -> acc
      | [], _ -> pack :: acc
      | hd :: tl, [] -> go tl [ hd ] acc
      | hdl :: tll, hdp :: _ when Poly.equal hdl hdp -> go tll (hdl :: pack) acc
      | hdl :: tll, _ -> go tll [ hdl ] (pack :: acc)
    in
    go list [] [] |> P05.rev
  ;;
end

(** 10. Run-length encoding. *)
module P10 = struct
  let encode (list : 'a list) : (int * 'a) list =
    let rec go packed acc =
      match packed with
      | [] -> acc
      | (hd :: _ as h) :: tl -> go tl ((P04.length h, hd) :: acc)
      | [] :: tl -> go tl acc
    in
    go (P09.pack list) [] |> P05.rev
  ;;
end

(** 11. Run-length encoding modificado. *)
module P11 = struct
  let encode (list : 'a list) : 'a rle list =
    let rec go encoded acc =
      match encoded with
      | [] -> acc
      | (1, el) :: rest -> go rest (One el :: acc)
      | (n, el) :: rest -> go rest (Many (n, el) :: acc)
    in
    go (P10.encode list) [] |> P05.rev
  ;;
end

(** 12. Decodificar uma lista run-length. *)
module P12 = struct
  let decode (list : 'a rle list) : 'a list =
    let rec go list acc =
      match list, acc with
      | [], _ -> acc
      | One x :: rest, _ -> go rest (x :: acc)
      | (Many (_, x) as hd) :: rest, _ -> go (rle_decr hd :: rest) (x :: acc)
    in
    go list [] |> P05.rev
  ;;
end

(** 13. Run-length encoding direto (sem criar as sublistas de [pack]). *)
module P13 = struct
  let encode (list : 'a list) : 'a rle list =
    let rec go list acc =
      match list, acc with
      | [], _ -> acc
      | hd :: tl, [] -> go tl [ One hd ]
      | (hd :: tl, (One x as hda) :: tla | hd :: tl, (Many (_, x) as hda) :: tla)
        when Poly.equal hd x -> go tl (rle_incr hda :: tla)
      | hd :: tl, One hda :: tla -> go tl (One hd :: acc)
      | hd :: tl, Many (n, x) :: tla -> go tl (One hd :: acc)
    in
    go list [] |> P05.rev
  ;;
end

(** 14. Duplicar os elementos. *)
module P14 = struct
  let duplicate (list : 'a list) : 'a list =
    let rec go list acc =
      match list with
      | [] -> acc
      | hd :: tl -> go tl (hd :: hd :: acc)
    in
    go list [] |> P05.rev
  ;;
end

(** 15. Replicar os elementos [n] vezes. *)
module P15 = struct
  let replicate (list : 'a list) (n : int) : 'a list =
    let rec prepend s n acc =
      match n with
      | 0 -> acc
      | n -> prepend s (n - 1) (s :: acc)
    in
    let rec go list acc =
      match list with
      | [] -> acc
      | hd :: tl -> go tl (prepend hd n acc)
    in
    go list [] |> P05.rev
  ;;
end

(** 16. Remover cada n-ésimo elemento. *)
module P16 = struct
  let drop (_l : 'a list) (_n : int) : 'a list = failwith "TODO: drop"
end

(** 17. Dividir uma lista em duas partes; a primeira tem tamanho [n]. *)
module P17 = struct
  let split (_l : 'a list) (_n : int) : 'a list * 'a list =
    failwith "TODO: split"
  ;;
end

(** 18. Fatia [i..k] (inclusive, índices a partir de 0). *)
module P18 = struct
  let slice (_l : 'a list) (_i : int) (_k : int) : 'a list =
    failwith "TODO: slice"
  ;;
end

(** 19. Rotacionar [n] posições para a esquerda. *)
module P19 = struct
  let rotate (_l : 'a list) (_n : int) : 'a list = failwith "TODO: rotate"
end

(** 20. Remover o k-ésimo elemento (índice a partir de 0). *)
module P20 = struct
  let remove_at (_k : int) (_l : 'a list) : 'a list = failwith "TODO: remove_at"
end

(** 21. Inserir um elemento na posição [k] (se [k] >= tamanho, insere no
    final). *)
module P21 = struct
  let insert_at (_x : 'a) (_k : int) (_l : 'a list) : 'a list =
    failwith "TODO: insert_at"
  ;;
end

(** 22. Lista com todos os inteiros de [a] até [b] (decrescente se
    [a > b]). *)
module P22 = struct
  let range (_a : int) (_b : int) : int list = failwith "TODO: range"
end

(** 23. Extrair [n] elementos aleatórios (sem repetir posições). *)
module P23 = struct
  let rand_select (_l : 'a list) (_n : int) : 'a list =
    failwith "TODO: rand_select"
  ;;
end

(** 24. Loteria: [n] números distintos sorteados em [1..m]. *)
module P24 = struct
  let lotto_select (_n : int) (_m : int) : int list =
    failwith "TODO: lotto_select"
  ;;
end

(** 25. Permutação aleatória. *)
module P25 = struct
  let permutation (_l : 'a list) : 'a list = failwith "TODO: permutation"
end

(** 26. Combinações de [k] elementos distintos. *)
module P26 = struct
  let extract (_k : int) (_l : 'a list) : 'a list list =
    failwith "TODO: extract"
  ;;
end

(** 27. Agrupar os elementos de um conjunto em subconjuntos disjuntos com os
    tamanhos dados. *)
module P27 = struct
  let group (_l : 'a list) (_sizes : int list) : 'a list list list =
    failwith "TODO: group"
  ;;
end

(** 28. Ordenar uma lista de listas por tamanho e por frequência do tamanho.
    As ordenações devem ser estáveis. *)
module P28 = struct
  let length_sort (_l : 'a list list) : 'a list list =
    failwith "TODO: length_sort"
  ;;

  let frequency_sort (_l : 'a list list) : 'a list list =
    failwith "TODO: frequency_sort"
  ;;
end

(* ======================================================================== *)
(* Aritmética                                                               *)
(* ======================================================================== *)

(** 31. Primalidade. *)
module P31 = struct
  let is_prime (_n : int) : bool = failwith "TODO: is_prime"
end

(** 32. Máximo divisor comum (algoritmo de Euclides). *)
module P32 = struct
  let gcd (_a : int) (_b : int) : int = failwith "TODO: gcd"
end

(** 33. Coprimos. *)
module P33 = struct
  let coprime (_a : int) (_b : int) : bool = failwith "TODO: coprime"
end

(** 34. Função totiente de Euler φ(m). *)
module P34 = struct
  let phi (_m : int) : int = failwith "TODO: phi"
end

(** 35. Fatores primos, em ordem crescente. *)
module P35 = struct
  let factors (_n : int) : int list = failwith "TODO: factors"
end

(** 36. Fatores primos com multiplicidade. *)
module P36 = struct
  let factors (_n : int) : (int * int) list = failwith "TODO: factors"
end

(** 37. Totiente de Euler (versão melhorada, usando [P36.factors]). *)
module P37 = struct
  let phi_improved (_m : int) : int = failwith "TODO: phi_improved"
end

(** 38. Comparar os dois métodos de cálculo do totiente: [timeit f x] devolve
    o tempo (em segundos) gasto para avaliar [f x]. Dica com Core:
    [Time_ns.now ()] e [Time_ns.diff]. *)
module P38 = struct
  let timeit (_f : 'a -> 'b) (_x : 'a) : float = failwith "TODO: timeit"
end

(** 39. Todos os primos no intervalo [a..b]. *)
module P39 = struct
  let all_primes (_a : int) (_b : int) : int list = failwith "TODO: all_primes"
end

(** 40. Conjectura de Goldbach: dois primos cuja soma é [n] (o menor primo
    possível primeiro). *)
module P40 = struct
  let goldbach (_n : int) : int * int = failwith "TODO: goldbach"
end

(** 41. Lista de composições de Goldbach para os pares em [a..b].
    [goldbach_limit a b lim] mantém só aquelas em que ambos os primos são
    maiores que [lim]. *)
module P41 = struct
  let goldbach_list (_a : int) (_b : int) : (int * (int * int)) list =
    failwith "TODO: goldbach_list"
  ;;

  let goldbach_limit (_a : int) (_b : int) (_lim : int)
    : (int * (int * int)) list
    =
    failwith "TODO: goldbach_limit"
  ;;
end

(* ======================================================================== *)
(* Lógica e códigos                                                         *)
(* ======================================================================== *)

(** 46. Tabela-verdade para duas variáveis. *)
module P46 = struct
  type bool_expr =
    | Var of string
    | Not of bool_expr
    | And of bool_expr * bool_expr
    | Or of bool_expr * bool_expr

  let table2 (_a : string) (_b : string) (_expr : bool_expr)
    : (bool * bool * bool) list
    =
    failwith "TODO: table2"
  ;;
end

(** 48. Tabela-verdade para uma lista de variáveis. *)
module P48 = struct
  type bool_expr = P46.bool_expr =
    | Var of string
    | Not of bool_expr
    | And of bool_expr * bool_expr
    | Or of bool_expr * bool_expr

  let table (_vars : string list) (_expr : bool_expr)
    : ((string * bool) list * bool) list
    =
    failwith "TODO: table"
  ;;
end

(** 49. Código de Gray de [n] bits. *)
module P49 = struct
  let gray (_n : int) : string list = failwith "TODO: gray"
end

(** 50. Código de Huffman: recebe pares (símbolo, frequência) e devolve pares
    (símbolo, código). *)
module P50 = struct
  let huffman (_fs : (string * int) list) : (string * string) list =
    failwith "TODO: huffman"
  ;;
end

(* ======================================================================== *)
(* Árvores binárias                                                         *)
(* ======================================================================== *)

(** 55. Árvores completamente balanceadas com [n] nós (valor ['x']). *)
module P55 = struct
  let cbal_tree (_n : int) : char binary_tree list = failwith "TODO: cbal_tree"
end

(** 56. Árvores simétricas (a subárvore direita é o espelho da esquerda,
    considerando só a estrutura). *)
module P56 = struct
  let is_symmetric (_t : 'a binary_tree) : bool = failwith "TODO: is_symmetric"
end

(** 57. Árvore binária de busca a partir de uma lista. *)
module P57 = struct
  let insert (_t : 'a binary_tree) (_x : 'a) : 'a binary_tree =
    failwith "TODO: insert"
  ;;

  let construct (_l : 'a list) : 'a binary_tree = failwith "TODO: construct"
end

(** 58. Gerar e testar: árvores completamente balanceadas e simétricas. *)
module P58 = struct
  let sym_cbal_trees (_n : int) : char binary_tree list =
    failwith "TODO: sym_cbal_trees"
  ;;
end

(** 59. Árvores balanceadas por altura, com altura [h]. *)
module P59 = struct
  let hbal_tree (_h : int) : char binary_tree list = failwith "TODO: hbal_tree"
end

(** 60. Árvores balanceadas por altura com um dado número de nós. *)
module P60 = struct
  let max_nodes (_h : int) : int = failwith "TODO: max_nodes"
  let min_nodes (_h : int) : int = failwith "TODO: min_nodes"
  let min_height (_n : int) : int = failwith "TODO: min_height"
  let max_height (_n : int) : int = failwith "TODO: max_height"

  let hbal_tree_nodes (_n : int) : char binary_tree list =
    failwith "TODO: hbal_tree_nodes"
  ;;
end

(** 61A. Contar as folhas. *)
module P61A = struct
  let count_leaves (_t : 'a binary_tree) : int = failwith "TODO: count_leaves"
end

(** 61B. Coletar as folhas em uma lista (da esquerda para a direita). *)
module P61B = struct
  let leaves (_t : 'a binary_tree) : 'a list = failwith "TODO: leaves"
end

(** 62A. Coletar os nós internos em uma lista (a ordem não importa). *)
module P62A = struct
  let internals (_t : 'a binary_tree) : 'a list = failwith "TODO: internals"
end

(** 62B. Coletar os nós de um dado nível (a raiz está no nível 1). *)
module P62B = struct
  let at_level (_t : 'a binary_tree) (_level : int) : 'a list =
    failwith "TODO: at_level"
  ;;
end

(** 63. Árvore binária completa. *)
module P63 = struct
  let complete_binary_tree (_l : 'a list) : 'a binary_tree =
    failwith "TODO: complete_binary_tree"
  ;;

  let is_complete_binary_tree (_n : int) (_t : 'a binary_tree) : bool =
    failwith "TODO: is_complete_binary_tree"
  ;;
end

(** 64. Layout (1): x = posição em ordem simétrica, y = profundidade. *)
module P64 = struct
  let layout_binary_tree_1 (_t : 'a binary_tree) : ('a * int * int) binary_tree =
    failwith "TODO: layout_binary_tree_1"
  ;;
end

(** 65. Layout (2): distância horizontal constante em cada nível. *)
module P65 = struct
  let layout_binary_tree_2 (_t : 'a binary_tree) : ('a * int * int) binary_tree =
    failwith "TODO: layout_binary_tree_2"
  ;;
end

(** 66. Layout (3): layout compacto e simétrico. *)
module P66 = struct
  let layout_binary_tree_3 (_t : 'a binary_tree) : ('a * int * int) binary_tree =
    failwith "TODO: layout_binary_tree_3"
  ;;
end

(** 67. Representação em string: ["a(b(d,e),c(,f(g,)))"]. *)
module P67 = struct
  let string_of_tree (_t : char binary_tree) : string =
    failwith "TODO: string_of_tree"
  ;;

  let tree_of_string (_s : string) : char binary_tree =
    failwith "TODO: tree_of_string"
  ;;
end

(** 68. Sequências em pré-ordem e em ordem simétrica. *)
module P68 = struct
  let preorder (_t : 'a binary_tree) : 'a list = failwith "TODO: preorder"
  let inorder (_t : 'a binary_tree) : 'a list = failwith "TODO: inorder"

  let pre_in_tree (_pre : 'a list) (_ino : 'a list) : 'a binary_tree =
    failwith "TODO: pre_in_tree"
  ;;
end

(** 69. Representação "dotstring": pré-ordem com ['.'] para cada subárvore
    vazia, ex.: ["abd..e..c.fg..."]. *)
module P69 = struct
  let dotstring_of_tree (_t : char binary_tree) : string =
    failwith "TODO: dotstring_of_tree"
  ;;

  let tree_of_dotstring (_s : string) : char binary_tree =
    failwith "TODO: tree_of_dotstring"
  ;;
end

(* ======================================================================== *)
(* Árvores multiárias                                                       *)
(* ======================================================================== *)

(** 70A. Construção a partir de uma string de nós: ["afg^^c^bd^e^^^"]. *)
module P70A = struct
  let string_of_tree (_t : char mult_tree) : string =
    failwith "TODO: string_of_tree"
  ;;

  let tree_of_string (_s : string) : char mult_tree =
    failwith "TODO: tree_of_string"
  ;;
end

(** 70B. Contar os nós. *)
module P70B = struct
  let count_nodes (_t : 'a mult_tree) : int = failwith "TODO: count_nodes"
end

(** 71. Comprimento interno de caminhos. *)
module P71 = struct
  let ipl (_t : 'a mult_tree) : int = failwith "TODO: ipl"
end

(** 72. Sequência bottom-up (pós-ordem). *)
module P72 = struct
  let bottom_up (_t : 'a mult_tree) : 'a list = failwith "TODO: bottom_up"
end

(** 73. Representação estilo Lisp: ["(a (f g) c (b d e))"]. *)
module P73 = struct
  let lispy (_t : char mult_tree) : string = failwith "TODO: lispy"
end

(* ======================================================================== *)
(* Grafos                                                                   *)
(* ======================================================================== *)

(** 80. Conversões entre representações de grafos:
    - edge-clause: lista de arestas [('h', 'g'); ...];
    - graph-term: o tipo [graph_term] (forma padrão);
    - lista de adjacência: [('b', ['c'; 'f']); ...], ordenada por nó, com os
      vizinhos ordenados;
    - forma "human-friendly": ["b-c f-c g-h d f-b k-f h-g"].

    Em [graph_term], [nodes] deve vir ordenado e sem repetição, e cada aresta
    aparece uma única vez (em qualquer orientação). *)
module P80 = struct
  let graph_of_edge_clauses (_edges : ('a * 'a) list) : 'a graph_term =
    failwith "TODO: graph_of_edge_clauses"
  ;;

  let edge_clauses_of_graph (_g : 'a graph_term) : ('a * 'a) list =
    failwith "TODO: edge_clauses_of_graph"
  ;;

  let adjacency_of_graph (_g : 'a graph_term) : ('a * 'a list) list =
    failwith "TODO: adjacency_of_graph"
  ;;

  let graph_of_adjacency (_adj : ('a * 'a list) list) : 'a graph_term =
    failwith "TODO: graph_of_adjacency"
  ;;

  let graph_of_human (_s : string) : char graph_term =
    failwith "TODO: graph_of_human"
  ;;

  let human_of_graph (_g : char graph_term) : string =
    failwith "TODO: human_of_graph"
  ;;
end

(** 81. Todos os caminhos acíclicos de [a] até [b]. *)
module P81 = struct
  let paths (_g : 'a graph_term) (_a : 'a) (_b : 'a) : 'a list list =
    failwith "TODO: paths"
  ;;
end

(** 82. Todos os ciclos começando (e terminando) em [a]. *)
module P82 = struct
  let cycles (_g : 'a graph_term) (_a : 'a) : 'a list list =
    failwith "TODO: cycles"
  ;;
end

(** 83. Todas as árvores geradoras; [is_tree] e [is_connected]. *)
module P83 = struct
  let s_tree (_g : 'a graph_term) : 'a graph_term list = failwith "TODO: s_tree"
  let is_tree (_g : 'a graph_term) : bool = failwith "TODO: is_tree"
  let is_connected (_g : 'a graph_term) : bool = failwith "TODO: is_connected"
end

(** 84. Árvore geradora mínima de um grafo rotulado (dica: Prim). *)
module P84 = struct
  type ('a, 'b) labeled_graph =
    { nodes : 'a list
    ; labeled_edges : ('a * 'a * 'b) list
    }

  let ms_tree (_g : ('a, 'b) labeled_graph) : ('a, 'b) labeled_graph =
    failwith "TODO: ms_tree"
  ;;
end

(** 85. Isomorfismo de grafos. *)
module P85 = struct
  let isomorphic (_g1 : 'a graph_term) (_g2 : 'b graph_term) : bool =
    failwith "TODO: isomorphic"
  ;;
end

(** 86. Grau dos nós e coloração (Welsh-Powell). As cores são inteiros a
    partir de 1. *)
module P86 = struct
  let degree (_g : 'a graph_term) (_node : 'a) : int = failwith "TODO: degree"

  let sort_by_degree (_g : 'a graph_term) : 'a list =
    failwith "TODO: sort_by_degree"
  ;;

  let coloring (_g : 'a graph_term) : ('a * int) list =
    failwith "TODO: coloring"
  ;;
end

(** 87. Busca em profundidade. [M.dfs_fold g n f acc] aplica [f] aos nós
    alcançáveis a partir de [n], em ordem de profundidade. *)
module P87 = struct
  module type GRAPH = sig
    type node = char
    type t

    val of_adjacency : (node * node list) list -> t
    val dfs_fold : t -> node -> ('a -> node -> 'a) -> 'a -> 'a
  end

  module M : GRAPH = struct
    type node = char
    type t = unit (* TODO: escolha uma representação *)

    let of_adjacency (_l : (node * node list) list) : t =
      failwith "TODO: of_adjacency"
    ;;

    let dfs_fold (_g : t) (_n : node) (_f : 'a -> node -> 'a) (_acc : 'a) : 'a =
      failwith "TODO: dfs_fold"
    ;;
  end
end

(** 88. Componentes conexas. *)
module P88 = struct
  let connected_components (_g : 'a graph_term) : 'a list list =
    failwith "TODO: connected_components"
  ;;
end

(** 89. Grafos bipartidos. *)
module P89 = struct
  let is_bipartite (_g : 'a graph_term) : bool = failwith "TODO: is_bipartite"
end

(** 90. Todos os grafos simples [k]-regulares com [n] nós (nós [1..n]),
    não isomorfos entre si. *)
module P90 = struct
  let k_regular (_n : int) (_k : int) : int graph_term list =
    failwith "TODO: k_regular"
  ;;
end

(* ======================================================================== *)
(* Diversos                                                                 *)
(* ======================================================================== *)

(** 91. N rainhas: cada solução é a lista das linhas (1..n) das rainhas,
    coluna a coluna. *)
module P91 = struct
  let queens_positions (_n : int) : int list list =
    failwith "TODO: queens_positions"
  ;;
end

(** 92. Passeio do cavalo num tabuleiro [n]x[n] (coordenadas de 1 a [n]). *)
module P92 = struct
  let jump (_n : int) (_pos : int * int) : (int * int) list =
    failwith "TODO: jump"
  ;;

  let knights_tour (_n : int) (_start : int * int) : (int * int) list option =
    failwith "TODO: knights_tour"
  ;;
end

(** 93. Conjectura de Von Koch: numerar os nós de uma árvore com 1..N de modo
    que as diferenças nas arestas sejam exatamente 1..N-1. *)
module P93 = struct
  let von_koch (_t : 'a graph_term) : ('a * int) list option =
    failwith "TODO: von_koch"
  ;;
end

(** 94. Quebra-cabeça aritmético: inserir operadores (e parênteses) entre os
    números, mantendo a ordem, de modo a formar uma equação [lhs = rhs]
    correta. A divisão é a divisão de racionais (não a inteira). *)
module P94 = struct
  type op =
    | Add
    | Sub
    | Mul
    | Div

  type expr =
    | Const of int
    | Binop of op * expr * expr

  let puzzle (_l : int list) : (expr * expr) list = failwith "TODO: puzzle"
end

(** 95. Números por extenso (dígito a dígito): 175 → ["one-seven-five"]. *)
module P95 = struct
  let full_words (_n : int) : string = failwith "TODO: full_words"
end

(** 96. Verificador de sintaxe de identificadores (Ada): começa com letra,
    seguido de letras/dígitos, opcionalmente separados por um único ['-]. *)
module P96 = struct
  let identifier (_s : string) : bool = failwith "TODO: identifier"
end

(** 97. Sudoku: tabuleiro 9x9 em linhas, com [0] para casas vazias. *)
module P97 = struct
  let sudoku (_board : int list list) : int list list option =
    failwith "TODO: sudoku"
  ;;
end

(** 98. Nonogramas: recebe as sequências das linhas e das colunas e devolve a
    grade (linha a linha). *)
module P98 = struct
  type element =
    | Empty
    | X

  let solve (_rows : int list list) (_cols : int list list)
    : element list list option
    =
    failwith "TODO: solve"
  ;;
end

(** 99. Palavras cruzadas. O [framework] é uma lista de linhas: ['.'] é uma
    casa vazia, uma letra é uma casa pré-preenchida e [' '] é uma casa
    bloqueada. Devolve o framework preenchido, usando cada palavra
    exatamente uma vez. *)
module P99 = struct
  let solve (_words : string list) (_framework : string list)
    : string list option
    =
    failwith "TODO: solve"
  ;;
end
