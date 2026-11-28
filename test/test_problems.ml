(* Testes para os OCaml 99 Problems (https://ocaml.org/exercises).

   Rode com [dune test]. Para pular os testes lentos: [dune exec
   test/test_problems.exe -- -q]. Para rodar só uma seção:
   [dune exec test/test_problems.exe -- test "Listas"].

   Os testes usam a Stdlib (e não Core) de propósito, para que a comparação
   polimórfica [=]/[compare] fique disponível. *)

open Problems

let check = Alcotest.check
let tc ?(speed = `Quick) name f = Alcotest.test_case name speed f
let slow name f = tc ~speed:`Slow name f
let sort l = List.sort compare l
let sort_uniq l = List.sort_uniq compare l

(* ------------------------------------------------------------------------ *)
(* Testables e helpers                                                      *)
(* ------------------------------------------------------------------------ *)

let rec pp_tree pp_v fmt = function
  | Empty -> Format.fprintf fmt "Empty"
  | Node (v, l, r) ->
    Format.fprintf
      fmt
      "@[<hov 1>Node (%a,@ %a,@ %a)@]"
      pp_v
      v
      (pp_tree pp_v)
      l
      (pp_tree pp_v)
      r
;;

let pp_char fmt c = Format.fprintf fmt "%C" c
let tree pp_v = Alcotest.testable (pp_tree pp_v) ( = )
let char_tree = tree pp_char
let int_tree = tree Format.pp_print_int

let layout_tree =
  tree (fun fmt (c, x, y) -> Format.fprintf fmt "(%C, %d, %d)" c x y)
;;

let rec pp_mtree fmt (T (c, sub)) =
  Format.fprintf
    fmt
    "@[<hov 1>T (%C,@ [%a])@]"
    c
    (Format.pp_print_list
       ~pp_sep:(fun fmt () -> Format.fprintf fmt ";@ ")
       pp_mtree)
    sub
;;

let mtree = Alcotest.testable pp_mtree ( = )

let pp_graph pp_v fmt g =
  let pp_list pp =
    Format.pp_print_list ~pp_sep:(fun f () -> Format.fprintf f "; ") pp
  in
  Format.fprintf
    fmt
    "{nodes = [%a]; edges = [%a]}"
    (pp_list pp_v)
    g.nodes
    (pp_list (fun f (a, b) -> Format.fprintf f "(%a, %a)" pp_v a pp_v b))
    g.edges
;;

(* Normaliza um grafo: nós ordenados, arestas com orientação (menor, maior)
   e ordenadas. Assim a comparação não depende da ordem escolhida. *)
let norm_graph g =
  { nodes = sort_uniq g.nodes
  ; edges =
      sort_uniq (List.map (fun (a, b) -> if a <= b then a, b else b, a) g.edges)
  }
;;

let char_graph =
  Alcotest.testable (pp_graph pp_char) (fun a b -> norm_graph a = norm_graph b)
;;

let leaf x = Node (x, Empty, Empty)

let rec height = function
  | Empty -> 0
  | Node (_, l, r) -> 1 + max (height l) (height r)
;;

let rec size = function
  | Empty -> 0
  | Node (_, l, r) -> 1 + size l + size r
;;

let rec is_hbal = function
  | Empty -> true
  | Node (_, l, r) -> abs (height l - height r) <= 1 && is_hbal l && is_hbal r
;;

let rec is_cbal = function
  | Empty -> true
  | Node (_, l, r) -> abs (size l - size r) <= 1 && is_cbal l && is_cbal r
;;

let neighbours g x =
  List.filter_map
    (fun (a, b) -> if a = x then Some b else if b = x then Some a else None)
    g.edges
;;

let adjacent g a b = List.mem (a, b) g.edges || List.mem (b, a) g.edges

(* Árvore usada nos problemas 61-69:
       a
      / \
     b   c
    / \   \
   d   e   f
          /
         g          *)
let example_tree =
  Node
    ( 'a'
    , Node ('b', leaf 'd', leaf 'e')
    , Node ('c', Empty, Node ('f', leaf 'g', Empty)) )
;;

(* Árvore multiária usada nos problemas 70-73. *)
let example_mtree =
  T
    ( 'a'
    , [ T ('f', [ T ('g', []) ])
      ; T ('c', [])
      ; T ('b', [ T ('d', []); T ('e', []) ])
      ] )
;;

let example_graph =
  { nodes = [ 'b'; 'c'; 'd'; 'f'; 'g'; 'h'; 'k' ]
  ; edges = [ 'h', 'g'; 'k', 'f'; 'f', 'b'; 'f', 'c'; 'c', 'b' ]
  }
;;

let spanning_graph =
  { nodes = [ 'a'; 'b'; 'c'; 'd'; 'e'; 'f'; 'g'; 'h' ]
  ; edges =
      [ 'a', 'b'
      ; 'a', 'd'
      ; 'b', 'c'
      ; 'b', 'e'
      ; 'c', 'e'
      ; 'd', 'e'
      ; 'd', 'f'
      ; 'd', 'g'
      ; 'e', 'h'
      ; 'f', 'g'
      ; 'g', 'h'
      ]
  }
;;

(* O grafo do problema 85 (é o cubo Q3). *)
let cube =
  { nodes = [ 1; 2; 3; 4; 5; 6; 7; 8 ]
  ; edges =
      [ 1, 5; 1, 6; 1, 7; 2, 5; 2, 6; 2, 8; 3, 5; 3, 7; 3, 8; 4, 6; 4, 7; 4, 8 ]
  }
;;

(* ======================================================================== *)
(* Listas                                                                   *)
(* ======================================================================== *)

let abc = [ "a"; "b"; "c"; "d"; "e"; "f"; "g"; "h"; "i"; "j" ]

let rle_list =
  [ "a"; "a"; "a"; "a"; "b"; "c"; "c"; "a"; "a"; "d"; "e"; "e"; "e"; "e" ]
;;

let pp_rle fmt = function
  | P11.One x -> Format.fprintf fmt "One %S" x
  | P11.Many (n, x) -> Format.fprintf fmt "Many (%d, %S)" n x
;;

let rle = Alcotest.testable pp_rle ( = )

let expected_rle =
  P11.
    [ Many (4, "a")
    ; One "b"
    ; Many (2, "c")
    ; Many (2, "a")
    ; One "d"
    ; Many (4, "e")
    ]
;;

let lists_tests =
  let open Alcotest in
  [ tc "01 last" (fun () ->
      check (option string) "abcd" (Some "d") (P01.last [ "a"; "b"; "c"; "d" ]);
      check (option string) "vazia" None (P01.last []))
  ; tc "02 last_two" (fun () ->
      check
        (option (pair string string))
        "abcd"
        (Some ("c", "d"))
        (P02.last_two [ "a"; "b"; "c"; "d" ]);
      check
        (option (pair string string))
        "um elemento"
        None
        (P02.last_two [ "a" ]);
      check (option (pair string string)) "vazia" None (P02.last_two []))
  ; tc "03 at" (fun () ->
      check
        (option string)
        "at 2"
        (Some "c")
        (P03.at 2 [ "a"; "b"; "c"; "d"; "e" ]);
      check (option string) "at 0" (Some "a") (P03.at 0 [ "a"; "b" ]);
      check (option string) "fora" None (P03.at 2 [ "a" ]))
  ; tc "04 length" (fun () ->
      check int "abc" 3 (P04.length [ "a"; "b"; "c" ]);
      check int "vazia" 0 (P04.length []);
      check
        int
        "grande (tail-rec)"
        1_000_000
        (P04.length (List.init 1_000_000 Fun.id)))
  ; tc "05 rev" (fun () ->
      check (list string) "abc" [ "c"; "b"; "a" ] (P05.rev [ "a"; "b"; "c" ]);
      check (list string) "vazia" [] (P05.rev []))
  ; tc "06 is_palindrome" (fun () ->
      check bool "xamax" true (P06.is_palindrome [ "x"; "a"; "m"; "a"; "x" ]);
      check bool "ab" false (P06.is_palindrome [ "a"; "b" ]);
      check bool "vazia" true (P06.is_palindrome []))
  ; tc "07 flatten" (fun () ->
      check
        (list string)
        "exemplo"
        [ "a"; "b"; "c"; "d"; "e" ]
        P07.(
          flatten
            [ One "a"; Many [ One "b"; Many [ One "c"; One "d" ]; One "e" ] ]);
      check (list string) "vazia" [] (P07.flatten []);
      check
        (list string)
        "Many vazio"
        []
        P07.(flatten [ Many []; Many [ Many [] ] ]))
  ; tc "08 compress" (fun () ->
      check
        (list string)
        "exemplo"
        [ "a"; "b"; "c"; "a"; "d"; "e" ]
        (P08.compress rle_list);
      check (list string) "vazia" [] (P08.compress []))
  ; tc "09 pack" (fun () ->
      check
        (list (list string))
        "exemplo"
        [ [ "a"; "a"; "a"; "a" ]
        ; [ "b" ]
        ; [ "c"; "c" ]
        ; [ "a"; "a" ]
        ; [ "d"; "d" ]
        ; [ "e"; "e"; "e"; "e" ]
        ]
        (P09.pack
           [ "a"
           ; "a"
           ; "a"
           ; "a"
           ; "b"
           ; "c"
           ; "c"
           ; "a"
           ; "a"
           ; "d"
           ; "d"
           ; "e"
           ; "e"
           ; "e"
           ; "e"
           ]);
      check (list (list string)) "vazia" [] (P09.pack []))
  ; tc "10 encode" (fun () ->
      check
        (list (pair int string))
        "exemplo"
        [ 4, "a"; 1, "b"; 2, "c"; 2, "a"; 1, "d"; 4, "e" ]
        (P10.encode rle_list);
      check (list (pair int string)) "vazia" [] (P10.encode []))
  ; tc "11 encode (modificado)" (fun () ->
      check (list rle) "exemplo" expected_rle (P11.encode rle_list);
      check (list rle) "vazia" [] (P11.encode []))
  ; tc "12 decode" (fun () ->
      check (list string) "exemplo" rle_list (P12.decode expected_rle);
      check (list string) "vazia" [] (P12.decode []))
  ; tc "13 encode (direto)" (fun () ->
      check (list rle) "exemplo" expected_rle (P13.encode rle_list);
      check (list rle) "vazia" [] (P13.encode []))
  ; tc "14 duplicate" (fun () ->
      check
        (list string)
        "exemplo"
        [ "a"; "a"; "b"; "b"; "c"; "c"; "c"; "c"; "d"; "d" ]
        (P14.duplicate [ "a"; "b"; "c"; "c"; "d" ]);
      check (list string) "vazia" [] (P14.duplicate []))
  ; tc "15 replicate" (fun () ->
      check
        (list string)
        "exemplo"
        [ "a"; "a"; "a"; "b"; "b"; "b"; "c"; "c"; "c" ]
        (P15.replicate [ "a"; "b"; "c" ] 3);
      check (list string) "zero vezes" [] (P15.replicate [ "a"; "b" ] 0))
  ; tc "16 drop" (fun () ->
      check
        (list string)
        "exemplo"
        [ "a"; "b"; "d"; "e"; "g"; "h"; "j" ]
        (P16.drop abc 3);
      check (list string) "a cada 1" [] (P16.drop abc 1);
      check (list string) "n > tamanho" abc (P16.drop abc 20))
  ; tc "17 split" (fun () ->
      check
        (pair (list string) (list string))
        "exemplo"
        ([ "a"; "b"; "c" ], [ "d"; "e"; "f"; "g"; "h"; "i"; "j" ])
        (P17.split abc 3);
      check
        (pair (list string) (list string))
        "n > tamanho"
        ([ "a"; "b"; "c"; "d" ], [])
        (P17.split [ "a"; "b"; "c"; "d" ] 5);
      check
        (pair (list string) (list string))
        "n = 0"
        ([], [ "a" ])
        (P17.split [ "a" ] 0))
  ; tc "18 slice" (fun () ->
      check
        (list string)
        "exemplo"
        [ "c"; "d"; "e"; "f"; "g" ]
        (P18.slice abc 2 6);
      check (list string) "um elemento" [ "a" ] (P18.slice abc 0 0))
  ; tc "19 rotate" (fun () ->
      let l = [ "a"; "b"; "c"; "d"; "e"; "f"; "g"; "h" ] in
      check
        (list string)
        "exemplo"
        [ "d"; "e"; "f"; "g"; "h"; "a"; "b"; "c" ]
        (P19.rotate l 3);
      check (list string) "zero" l (P19.rotate l 0);
      check (list string) "tamanho" l (P19.rotate l 8);
      check (list string) "maior que tamanho" (P19.rotate l 3) (P19.rotate l 11);
      check (list string) "vazia" [] (P19.rotate [] 3))
  ; tc "20 remove_at" (fun () ->
      check
        (list string)
        "exemplo"
        [ "a"; "c"; "d" ]
        (P20.remove_at 1 [ "a"; "b"; "c"; "d" ]);
      check (list string) "primeiro" [ "b" ] (P20.remove_at 0 [ "a"; "b" ]))
  ; tc "21 insert_at" (fun () ->
      check
        (list string)
        "exemplo"
        [ "a"; "alfa"; "b"; "c"; "d" ]
        (P21.insert_at "alfa" 1 [ "a"; "b"; "c"; "d" ]);
      check
        (list string)
        "início"
        [ "x"; "a"; "b" ]
        (P21.insert_at "x" 0 [ "a"; "b" ]);
      check
        (list string)
        "além do fim"
        [ "a"; "b"; "x" ]
        (P21.insert_at "x" 10 [ "a"; "b" ]))
  ; tc "22 range" (fun () ->
      check (list int) "crescente" [ 4; 5; 6; 7; 8; 9 ] (P22.range 4 9);
      check (list int) "decrescente" [ 9; 8; 7; 6; 5; 4 ] (P22.range 9 4);
      check (list int) "um só" [ 3 ] (P22.range 3 3))
  ; tc "23 rand_select" (fun () ->
      let l = [ "a"; "b"; "c"; "d"; "e"; "f"; "g"; "h" ] in
      let r = P23.rand_select l 3 in
      check int "tamanho" 3 (List.length r);
      check
        bool
        "elementos da lista"
        true
        (List.for_all (fun x -> List.mem x l) r);
      check int "sem repetição" 3 (List.length (sort_uniq r)))
  ; tc "24 lotto_select" (fun () ->
      let r = P24.lotto_select 6 49 in
      check int "tamanho" 6 (List.length r);
      check int "distintos" 6 (List.length (sort_uniq r));
      check bool "em 1..49" true (List.for_all (fun x -> x >= 1 && x <= 49) r))
  ; tc "25 permutation" (fun () ->
      let l = [ "a"; "b"; "c"; "d"; "e"; "f" ] in
      check (list string) "mesmos elementos" l (sort (P25.permutation l));
      check (list string) "vazia" [] (P25.permutation []))
  ; tc "26 extract" (fun () ->
      check
        (list (list string))
        "exemplo"
        [ [ "a"; "b" ]
        ; [ "a"; "c" ]
        ; [ "a"; "d" ]
        ; [ "b"; "c" ]
        ; [ "b"; "d" ]
        ; [ "c"; "d" ]
        ]
        (sort (List.map sort (P26.extract 2 [ "a"; "b"; "c"; "d" ])));
      check (list (list string)) "k = 0" [ [] ] (P26.extract 0 [ "a"; "b" ]);
      check
        int
        "C(12,3)"
        220
        (List.length (P26.extract 3 (List.init 12 Fun.id))))
  ; tc "27 group" (fun () ->
      let norm g = sort (List.map (List.map sort) g) in
      let expected =
        [ [ [ "a"; "b" ]; [ "c" ] ]
        ; [ [ "a"; "c" ]; [ "b" ] ]
        ; [ [ "b"; "c" ]; [ "a" ] ]
        ; [ [ "a"; "b" ]; [ "d" ] ]
        ; [ [ "a"; "c" ]; [ "d" ] ]
        ; [ [ "b"; "c" ]; [ "d" ] ]
        ; [ [ "a"; "d" ]; [ "b" ] ]
        ; [ [ "b"; "d" ]; [ "a" ] ]
        ; [ [ "a"; "d" ]; [ "c" ] ]
        ; [ [ "b"; "d" ]; [ "c" ] ]
        ; [ [ "c"; "d" ]; [ "a" ] ]
        ; [ [ "c"; "d" ]; [ "b" ] ]
        ]
      in
      check
        (list (list (list string)))
        "exemplo"
        (norm expected)
        (norm (P27.group [ "a"; "b"; "c"; "d" ] [ 2; 1 ]));
      check
        int
        "9 pessoas em 2, 3 e 4"
        1260
        (List.length (P27.group (List.init 9 Fun.id) [ 2; 3; 4 ])))
  ; tc "28 length_sort / frequency_sort" (fun () ->
      let input =
        [ [ "a"; "b"; "c" ]
        ; [ "d"; "e" ]
        ; [ "f"; "g"; "h" ]
        ; [ "d"; "e" ]
        ; [ "i"; "j"; "k"; "l" ]
        ; [ "m"; "n" ]
        ; [ "o" ]
        ]
      in
      check
        (list (list string))
        "length_sort"
        [ [ "o" ]
        ; [ "d"; "e" ]
        ; [ "d"; "e" ]
        ; [ "m"; "n" ]
        ; [ "a"; "b"; "c" ]
        ; [ "f"; "g"; "h" ]
        ; [ "i"; "j"; "k"; "l" ]
        ]
        (P28.length_sort input);
      check
        (list (list string))
        "frequency_sort"
        [ [ "i"; "j"; "k"; "l" ]
        ; [ "o" ]
        ; [ "a"; "b"; "c" ]
        ; [ "f"; "g"; "h" ]
        ; [ "d"; "e" ]
        ; [ "d"; "e" ]
        ; [ "m"; "n" ]
        ]
        (P28.frequency_sort input))
  ]
;;

(* ======================================================================== *)
(* Aritmética                                                               *)
(* ======================================================================== *)

let arithmetic_tests =
  let open Alcotest in
  [ tc "31 is_prime" (fun () ->
      check bool "1" false (P31.is_prime 1);
      check bool "2" true (P31.is_prime 2);
      check bool "7" true (P31.is_prime 7);
      check bool "12" false (P31.is_prime 12);
      check bool "97" true (P31.is_prime 97);
      check bool "91" false (P31.is_prime 91))
  ; tc "32 gcd" (fun () ->
      check int "13 27" 1 (P32.gcd 13 27);
      check int "20536 7826" 2 (P32.gcd 20536 7826);
      check int "12 18" 6 (P32.gcd 12 18);
      check int "0 5" 5 (P32.gcd 0 5))
  ; tc "33 coprime" (fun () ->
      check bool "13 27" true (P33.coprime 13 27);
      check bool "20536 7826" false (P33.coprime 20536 7826))
  ; tc "34 phi" (fun () ->
      check int "1" 1 (P34.phi 1);
      check int "10" 4 (P34.phi 10);
      check int "13" 12 (P34.phi 13))
  ; tc "35 factors" (fun () ->
      check (list int) "315" [ 3; 3; 5; 7 ] (P35.factors 315);
      check (list int) "2" [ 2 ] (P35.factors 2);
      check (list int) "1" [] (P35.factors 1);
      check (list int) "1024" (List.init 10 (fun _ -> 2)) (P35.factors 1024))
  ; tc "36 factors (multiplicidade)" (fun () ->
      check (list (pair int int)) "315" [ 3, 2; 5, 1; 7, 1 ] (P36.factors 315);
      check (list (pair int int)) "1" [] (P36.factors 1))
  ; tc "37 phi_improved" (fun () ->
      check int "10" 4 (P37.phi_improved 10);
      check int "13" 12 (P37.phi_improved 13);
      List.iter
        (fun n ->
           check
             int
             (Printf.sprintf "phi %d" n)
             (P34.phi n)
             (P37.phi_improved n))
        (List.init 200 (fun i -> i + 1)))
  ; tc "38 timeit" (fun () ->
      let t = P38.timeit P34.phi 10090 in
      check bool "tempo >= 0" true (t >= 0.0))
  ; tc "39 all_primes" (fun () ->
      check (list int) "1..10" [ 2; 3; 5; 7 ] (P39.all_primes 1 10);
      check int "2..7920" 1000 (List.length (P39.all_primes 2 7920)))
  ; tc "40 goldbach" (fun () ->
      check (pair int int) "28" (5, 23) (P40.goldbach 28);
      check (pair int int) "4" (2, 2) (P40.goldbach 4);
      List.iter
        (fun n ->
           let a, b = P40.goldbach n in
           check
             bool
             (Printf.sprintf "%d" n)
             true
             (a + b = n && P31.is_prime a && P31.is_prime b))
        (List.init 100 (fun i -> (2 * i) + 4)))
  ; tc "41 goldbach_list / goldbach_limit" (fun () ->
      check
        (list (pair int (pair int int)))
        "9..20"
        [ 10, (3, 7)
        ; 12, (5, 7)
        ; 14, (3, 11)
        ; 16, (3, 13)
        ; 18, (5, 13)
        ; 20, (3, 17)
        ]
        (P41.goldbach_list 9 20);
      check
        (list (pair int (pair int int)))
        "1..2000 > 50"
        [ 992, (73, 919); 1382, (61, 1321); 1856, (67, 1789); 1928, (61, 1867) ]
        (P41.goldbach_limit 1 2000 50))
  ]
;;

(* ======================================================================== *)
(* Lógica e códigos                                                         *)
(* ======================================================================== *)

let logic_tests =
  let open Alcotest in
  [ tc "46 table2" (fun () ->
      check
        (list (triple bool bool bool))
        "a and (a or b)"
        [ true, true, true
        ; true, false, true
        ; false, true, false
        ; false, false, false
        ]
        P46.(table2 "a" "b" (And (Var "a", Or (Var "a", Var "b"))));
      check
        (list (triple bool bool bool))
        "not a or b"
        [ true, true, true
        ; true, false, false
        ; false, true, true
        ; false, false, true
        ]
        P46.(table2 "a" "b" (Or (Not (Var "a"), Var "b"))))
  ; tc "48 table" (fun () ->
      check
        (list (pair (list (pair string bool)) bool))
        "exemplo"
        [ [ "a", true; "b", true ], true
        ; [ "a", true; "b", false ], true
        ; [ "a", false; "b", true ], false
        ; [ "a", false; "b", false ], false
        ]
        P48.(table [ "a"; "b" ] (And (Var "a", Or (Var "a", Var "b"))));
      let t =
        P48.(table [ "a"; "b"; "c" ] (Or (Var "a", And (Var "b", Var "c"))))
      in
      check int "3 variáveis" 8 (List.length t);
      check int "linhas verdadeiras" 5 (List.length (List.filter snd t)))
  ; tc "49 gray" (fun () ->
      check (list string) "1" [ "0"; "1" ] (P49.gray 1);
      check (list string) "2" [ "00"; "01"; "11"; "10" ] (P49.gray 2);
      check
        (list string)
        "3"
        [ "000"; "001"; "011"; "010"; "110"; "111"; "101"; "100" ]
        (P49.gray 3))
  ; tc "50 huffman" (fun () ->
      let fs = [ "a", 45; "b", 13; "c", 12; "d", 16; "e", 9; "f", 5 ] in
      let codes = P50.huffman fs in
      check
        (list string)
        "todos os símbolos"
        [ "a"; "b"; "c"; "d"; "e"; "f" ]
        (sort (List.map fst codes));
      let is_prefix p s =
        String.length p <= String.length s
        && String.sub s 0 (String.length p) = p
      in
      let cs = List.map snd codes in
      check
        bool
        "livre de prefixo"
        true
        (List.for_all
           (fun a -> List.for_all (fun b -> a == b || not (is_prefix a b)) cs)
           cs);
      check
        bool
        "só 0 e 1"
        true
        (List.for_all (String.for_all (fun c -> c = '0' || c = '1')) cs);
      let cost =
        List.fold_left
          (fun acc (s, c) -> acc + (List.assoc s fs * String.length c))
          0
          codes
      in
      check int "custo ótimo" 224 cost)
  ]
;;

(* ======================================================================== *)
(* Árvores binárias                                                         *)
(* ======================================================================== *)

let binary_tree_tests =
  let open Alcotest in
  [ tc "55 cbal_tree" (fun () ->
      let x = 'x' in
      let expected =
        [ Node (x, leaf x, Node (x, leaf x, Empty))
        ; Node (x, leaf x, Node (x, Empty, leaf x))
        ; Node (x, Node (x, leaf x, Empty), leaf x)
        ; Node (x, Node (x, Empty, leaf x), leaf x)
        ]
      in
      check (list char_tree) "4 nós" (sort expected) (sort (P55.cbal_tree 4));
      check (list char_tree) "0 nós" [ Empty ] (P55.cbal_tree 0);
      let ts = P55.cbal_tree 10 in
      check
        bool
        "10 nós: balanceadas"
        true
        (List.for_all (fun t -> is_cbal t && size t = 10) ts);
      check
        int
        "10 nós: distintas"
        (List.length ts)
        (List.length (sort_uniq ts)))
  ; tc "56 is_symmetric" (fun () ->
      check bool "vazia" true (P56.is_symmetric Empty);
      check bool "folha" true (P56.is_symmetric (leaf 1));
      check
        bool
        "dois filhos"
        true
        (P56.is_symmetric (Node (1, leaf 2, leaf 3)));
      check
        bool
        "só esquerda"
        false
        (P56.is_symmetric (Node (1, leaf 2, Empty)));
      check
        bool
        "espelho"
        true
        (P56.is_symmetric
           (Node (1, Node (2, leaf 3, Empty), Node (4, Empty, leaf 5))));
      check
        bool
        "não espelho"
        false
        (P56.is_symmetric
           (Node (1, Node (2, leaf 3, Empty), Node (4, leaf 5, Empty)))))
  ; tc "57 construct" (fun () ->
      check int_tree "insert em vazia" (leaf 1) (P57.insert Empty 1);
      check
        int_tree
        "exemplo"
        (Node (3, Node (2, leaf 1, Empty), Node (5, Empty, leaf 7)))
        (P57.construct [ 3; 2; 5; 7; 1 ]);
      check
        bool
        "simétrica"
        true
        (P56.is_symmetric (P57.construct [ 5; 3; 18; 1; 4; 12; 21 ]));
      check
        bool
        "não simétrica"
        false
        (P56.is_symmetric (P57.construct [ 3; 2; 5; 7; 4 ])))
  ; tc "58 sym_cbal_trees" (fun () ->
      let x = 'x' in
      check
        (list char_tree)
        "5 nós"
        (sort
           [ Node (x, Node (x, leaf x, Empty), Node (x, Empty, leaf x))
           ; Node (x, Node (x, Empty, leaf x), Node (x, leaf x, Empty))
           ])
        (sort (P58.sym_cbal_trees 5)))
  ; slow "58 sym_cbal_trees 57" (fun () ->
      check int "57 nós" 256 (List.length (P58.sym_cbal_trees 57)))
  ; tc "59 hbal_tree" (fun () ->
      check (list char_tree) "altura 0" [ Empty ] (P59.hbal_tree 0);
      check (list char_tree) "altura 1" [ leaf 'x' ] (P59.hbal_tree 1);
      let ts = P59.hbal_tree 3 in
      check int "altura 3: quantidade" 15 (List.length ts);
      check int "altura 3: distintas" 15 (List.length (sort_uniq ts));
      check
        bool
        "altura 3: balanceadas"
        true
        (List.for_all (fun t -> is_hbal t && height t = 3) ts))
  ; tc "60 hbal_tree_nodes" (fun () ->
      check int "max_nodes 3" 7 (P60.max_nodes 3);
      check
        (list int)
        "min_nodes 0..5"
        [ 0; 1; 2; 4; 7; 12 ]
        (List.map P60.min_nodes [ 0; 1; 2; 3; 4; 5 ]);
      check
        (list int)
        "min_height"
        [ 0; 1; 2; 3; 3; 4 ]
        (List.map P60.min_height [ 0; 1; 2; 4; 7; 8 ]);
      check
        (list int)
        "max_height"
        [ 0; 1; 2; 3; 4; 4; 5 ]
        (List.map P60.max_height [ 0; 1; 2; 4; 7; 11; 12 ]);
      check (list char_tree) "0 nós" [ Empty ] (P60.hbal_tree_nodes 0);
      check int "3 nós" 1 (List.length (P60.hbal_tree_nodes 3));
      check int "4 nós" 4 (List.length (P60.hbal_tree_nodes 4));
      let ts = P60.hbal_tree_nodes 15 in
      check int "15 nós" 1553 (List.length ts);
      check
        bool
        "15 nós: válidas"
        true
        (List.for_all (fun t -> is_hbal t && size t = 15) ts))
  ; tc "61A count_leaves" (fun () ->
      check int "vazia" 0 (P61A.count_leaves Empty);
      check int "folha" 1 (P61A.count_leaves (leaf 1));
      check int "exemplo" 3 (P61A.count_leaves example_tree))
  ; tc "61B leaves" (fun () ->
      check (list char) "vazia" [] (P61B.leaves Empty);
      check (list char) "exemplo" [ 'd'; 'e'; 'g' ] (P61B.leaves example_tree))
  ; tc "62A internals" (fun () ->
      check (list char) "folha" [] (P62A.internals (leaf 'a'));
      check
        (list char)
        "exemplo"
        [ 'a'; 'b'; 'c'; 'f' ]
        (sort (P62A.internals example_tree)))
  ; tc "62B at_level" (fun () ->
      check (list char) "nível 1" [ 'a' ] (P62B.at_level example_tree 1);
      check (list char) "nível 2" [ 'b'; 'c' ] (P62B.at_level example_tree 2);
      check
        (list char)
        "nível 3"
        [ 'd'; 'e'; 'f' ]
        (P62B.at_level example_tree 3);
      check (list char) "nível 5" [] (P62B.at_level example_tree 5))
  ; tc "63 complete_binary_tree" (fun () ->
      let t = P63.complete_binary_tree [ 1; 2; 3; 4; 5; 6 ] in
      check
        int_tree
        "exemplo"
        (Node (1, Node (2, leaf 4, leaf 5), Node (3, leaf 6, Empty)))
        t;
      check int_tree "vazia" Empty (P63.complete_binary_tree []);
      check bool "é completa" true (P63.is_complete_binary_tree 6 t);
      check bool "número errado de nós" false (P63.is_complete_binary_tree 5 t);
      check
        bool
        "não é completa"
        false
        (P63.is_complete_binary_tree 7 example_tree))
  ; tc "64 layout_binary_tree_1" (fun () ->
      let t =
        Node
          ( 'n'
          , Node
              ( 'k'
              , Node
                  ('c', leaf 'a', Node ('h', Node ('g', leaf 'e', Empty), Empty))
              , leaf 'm' )
          , Node ('u', Node ('p', Empty, Node ('s', leaf 'q', Empty)), Empty) )
      in
      let l v x y = leaf (v, x, y) in
      check
        layout_tree
        "exemplo"
        (Node
           ( ('n', 8, 1)
           , Node
               ( ('k', 6, 2)
               , Node
                   ( ('c', 2, 3)
                   , l 'a' 1 4
                   , Node
                       (('h', 5, 4), Node (('g', 4, 5), l 'e' 3 6, Empty), Empty)
                   )
               , l 'm' 7 3 )
           , Node
               ( ('u', 12, 2)
               , Node
                   (('p', 9, 3), Empty, Node (('s', 11, 4), l 'q' 10 5, Empty))
               , Empty ) ))
        (P64.layout_binary_tree_1 t))
  ; tc "65 layout_binary_tree_2" (fun () ->
      let t =
        Node
          ( 'n'
          , Node
              ( 'k'
              , Node ('c', leaf 'a', Node ('e', leaf 'd', leaf 'g'))
              , leaf 'm' )
          , Node ('u', Node ('p', Empty, leaf 'q'), Empty) )
      in
      let l v x y = leaf (v, x, y) in
      check
        layout_tree
        "exemplo"
        (Node
           ( ('n', 15, 1)
           , Node
               ( ('k', 7, 2)
               , Node
                   ( ('c', 3, 3)
                   , l 'a' 1 4
                   , Node (('e', 5, 4), l 'd' 4 5, l 'g' 6 5) )
               , l 'm' 11 3 )
           , Node (('u', 23, 2), Node (('p', 19, 3), Empty, l 'q' 21 4), Empty)
           ))
        (P65.layout_binary_tree_2 t))
  ; tc "66 layout_binary_tree_3" (fun () ->
      let t =
        Node
          ( 'n'
          , Node
              ( 'k'
              , Node
                  ('c', leaf 'a', Node ('h', Node ('g', leaf 'e', Empty), Empty))
              , leaf 'm' )
          , Node ('u', Node ('p', Empty, Node ('s', leaf 'q', Empty)), Empty) )
      in
      let l v x y = leaf (v, x, y) in
      check
        layout_tree
        "exemplo"
        (Node
           ( ('n', 5, 1)
           , Node
               ( ('k', 3, 2)
               , Node
                   ( ('c', 2, 3)
                   , l 'a' 1 4
                   , Node
                       (('h', 3, 4), Node (('g', 2, 5), l 'e' 1 6, Empty), Empty)
                   )
               , l 'm' 4 3 )
           , Node
               ( ('u', 7, 2)
               , Node (('p', 6, 3), Empty, Node (('s', 7, 4), l 'q' 6 5, Empty))
               , Empty ) ))
        (P66.layout_binary_tree_3 t))
  ; tc "67 string_of_tree / tree_of_string" (fun () ->
      let s = "a(b(d,e),c(,f(g,)))" in
      check string "string_of_tree" s (P67.string_of_tree example_tree);
      check char_tree "tree_of_string" example_tree (P67.tree_of_string s);
      check string "vazia" "" (P67.string_of_tree Empty);
      check char_tree "folha" (leaf 'x') (P67.tree_of_string "x"))
  ; tc "68 preorder / inorder / pre_in_tree" (fun () ->
      check
        (list int)
        "preorder simples"
        [ 1; 2 ]
        (P68.preorder (Node (1, leaf 2, Empty)));
      let pre = [ 'a'; 'b'; 'd'; 'e'; 'c'; 'f'; 'g' ] in
      let ino = [ 'd'; 'b'; 'e'; 'a'; 'c'; 'g'; 'f' ] in
      check (list char) "preorder" pre (P68.preorder example_tree);
      check (list char) "inorder" ino (P68.inorder example_tree);
      check char_tree "pre_in_tree" example_tree (P68.pre_in_tree pre ino);
      check char_tree "vazia" Empty (P68.pre_in_tree [] []))
  ; tc "69 dotstring" (fun () ->
      let s = "abd..e..c.fg..." in
      check string "dotstring_of_tree" s (P69.dotstring_of_tree example_tree);
      check char_tree "tree_of_dotstring" example_tree (P69.tree_of_dotstring s);
      check string "vazia" "." (P69.dotstring_of_tree Empty))
  ]
;;

(* ======================================================================== *)
(* Árvores multiárias                                                       *)
(* ======================================================================== *)

let mult_tree_tests =
  let open Alcotest in
  [ tc "70A string_of_tree / tree_of_string" (fun () ->
      let s = "afg^^c^bd^e^^^" in
      check string "string_of_tree" s (P70A.string_of_tree example_mtree);
      check mtree "tree_of_string" example_mtree (P70A.tree_of_string s);
      check string "folha" "a^" (P70A.string_of_tree (T ('a', []))))
  ; tc "70B count_nodes" (fun () ->
      check int "2 nós" 2 (P70B.count_nodes (T ('a', [ T ('f', []) ])));
      check int "exemplo" 7 (P70B.count_nodes example_mtree))
  ; tc "71 ipl" (fun () ->
      check int "exemplo" 9 (P71.ipl example_mtree);
      check int "folha" 0 (P71.ipl (T ('a', []))))
  ; tc "72 bottom_up" (fun () ->
      check
        (list char)
        "simples"
        [ 'b'; 'a' ]
        (P72.bottom_up (T ('a', [ T ('b', []) ])));
      check
        (list char)
        "exemplo"
        [ 'g'; 'f'; 'c'; 'd'; 'e'; 'b'; 'a' ]
        (P72.bottom_up example_mtree))
  ; tc "73 lispy" (fun () ->
      check string "folha" "a" (P73.lispy (T ('a', [])));
      check string "um filho" "(a b)" (P73.lispy (T ('a', [ T ('b', []) ])));
      check string "exemplo" "(a (f g) c (b d e))" (P73.lispy example_mtree))
  ]
;;

(* ======================================================================== *)
(* Grafos                                                                   *)
(* ======================================================================== *)

let rec is_connected_graph g =
  match g.nodes with
  | [] -> true
  | start :: _ ->
    let rec visit seen = function
      | [] -> seen
      | x :: rest when List.mem x seen -> visit seen rest
      | x :: rest -> visit (x :: seen) (neighbours g x @ rest)
    in
    List.length (sort_uniq (visit [] [ start ]))
    = List.length (sort_uniq g.nodes)

and is_spanning_tree_of g t =
  sort_uniq t.nodes = sort_uniq g.nodes
  && List.length t.edges = List.length g.nodes - 1
  && List.for_all (fun (a, b) -> adjacent g a b) t.edges
  && is_connected_graph t
;;

let graph_tests =
  let open Alcotest in
  [ tc "80 conversões" (fun () ->
      let edges = example_graph.edges in
      let g = P80.graph_of_edge_clauses edges in
      check
        (list char)
        "nós ordenados (sem isolados)"
        [ 'b'; 'c'; 'f'; 'g'; 'h'; 'k' ]
        g.nodes;
      check
        char_graph
        "graph_of_edge_clauses"
        { example_graph with nodes = g.nodes }
        g;
      check
        (list (pair char char))
        "edge_clauses_of_graph"
        (norm_graph example_graph).edges
        (norm_graph
           { example_graph with
             edges = P80.edge_clauses_of_graph example_graph
           })
          .edges;
      let adj =
        [ 'b', [ 'c'; 'f' ]
        ; 'c', [ 'b'; 'f' ]
        ; 'd', []
        ; 'f', [ 'b'; 'c'; 'k' ]
        ; 'g', [ 'h' ]
        ; 'h', [ 'g' ]
        ; 'k', [ 'f' ]
        ]
      in
      check
        (list (pair char (list char)))
        "adjacency_of_graph"
        adj
        (P80.adjacency_of_graph example_graph);
      check
        char_graph
        "graph_of_adjacency"
        example_graph
        (P80.graph_of_adjacency adj);
      check
        char_graph
        "graph_of_human"
        example_graph
        (P80.graph_of_human "b-c f-c g-h d f-b k-f h-g");
      check
        char_graph
        "human_of_graph (ida e volta)"
        example_graph
        (P80.graph_of_human (P80.human_of_graph example_graph)))
  ; tc "81 paths" (fun () ->
      check
        (list (list char))
        "f -> b"
        [ [ 'f'; 'b' ]; [ 'f'; 'c'; 'b' ] ]
        (sort (P81.paths example_graph 'f' 'b'));
      check
        (list (list char))
        "sem caminho"
        []
        (P81.paths example_graph 'f' 'd'))
  ; tc "82 cycles" (fun () ->
      check
        (list (list char))
        "a partir de f"
        (sort
           [ [ 'f'; 'b'; 'c'; 'f' ]
           ; [ 'f'; 'c'; 'f' ]
           ; [ 'f'; 'c'; 'b'; 'f' ]
           ; [ 'f'; 'b'; 'f' ]
           ; [ 'f'; 'k'; 'f' ]
           ])
        (sort (P82.cycles example_graph 'f'));
      check (list (list char)) "nó isolado" [] (P82.cycles example_graph 'd'))
  ; tc "83 s_tree / is_tree / is_connected" (fun () ->
      let triangle =
        { nodes = [ 'a'; 'b'; 'c' ]; edges = [ 'a', 'b'; 'b', 'c'; 'a', 'c' ] }
      in
      check int "triângulo" 3 (List.length (P83.s_tree triangle));
      let ts = P83.s_tree spanning_graph in
      check int "grafo do exemplo" 112 (List.length ts);
      check
        bool
        "todas são árvores geradoras"
        true
        (List.for_all (is_spanning_tree_of spanning_graph) ts);
      check
        int
        "distintas"
        112
        (List.length (sort_uniq (List.map norm_graph ts)));
      check
        bool
        "is_tree (árvore)"
        true
        (P83.is_tree
           { nodes = [ 'a'; 'b'; 'c' ]; edges = [ 'a', 'b'; 'b', 'c' ] });
      check bool "is_tree (com ciclo)" false (P83.is_tree triangle);
      check bool "is_tree (desconexo)" false (P83.is_tree example_graph);
      check bool "is_connected" true (P83.is_connected spanning_graph);
      check bool "não conexo" false (P83.is_connected example_graph))
  ; tc "84 ms_tree" (fun () ->
      let g =
        { P84.nodes = [ 'a'; 'b'; 'c'; 'd'; 'e'; 'f'; 'g'; 'h' ]
        ; labeled_edges =
            [ 'a', 'b', 5
            ; 'a', 'd', 3
            ; 'b', 'c', 2
            ; 'b', 'e', 4
            ; 'c', 'e', 6
            ; 'd', 'e', 7
            ; 'd', 'f', 4
            ; 'd', 'g', 3
            ; 'e', 'h', 5
            ; 'f', 'g', 4
            ; 'g', 'h', 1
            ]
        }
      in
      let t = P84.ms_tree g in
      let as_graph =
        { nodes = t.P84.nodes
        ; edges = List.map (fun (a, b, _) -> a, b) t.labeled_edges
        }
      in
      let base =
        { nodes = g.nodes
        ; edges = List.map (fun (a, b, _) -> a, b) g.labeled_edges
        }
      in
      check bool "é árvore geradora" true (is_spanning_tree_of base as_graph);
      check
        bool
        "arestas com os pesos originais"
        true
        (List.for_all
           (fun (a, b, w) ->
              List.mem (a, b, w) g.labeled_edges
              || List.mem (b, a, w) g.labeled_edges)
           t.labeled_edges);
      check
        int
        "peso mínimo"
        22
        (List.fold_left (fun acc (_, _, w) -> acc + w) 0 t.labeled_edges))
  ; tc "85 isomorphic" (fun () ->
      let relabeled =
        { nodes =
            List.map (fun n -> Char.chr (Char.code 'a' + n - 1)) cube.nodes
        ; edges =
            List.map
              (fun (a, b) ->
                 ( Char.chr (Char.code 'a' + b - 1)
                 , Char.chr (Char.code 'a' + a - 1) ))
              cube.edges
        }
      in
      check bool "mesmo grafo renomeado" true (P85.isomorphic cube relabeled);
      let k4 o =
        List.concat_map
          (fun a ->
             List.filter_map
               (fun b -> if a < b then Some (a + o, b + o) else None)
               [ 1; 2; 3; 4 ])
          [ 1; 2; 3; 4 ]
      in
      let two_k4 =
        { nodes = [ 1; 2; 3; 4; 5; 6; 7; 8 ]; edges = k4 0 @ k4 4 }
      in
      check
        bool
        "mesmos graus, não isomorfos"
        false
        (P85.isomorphic cube two_k4);
      check
        bool
        "tamanhos diferentes"
        false
        (P85.isomorphic cube { nodes = [ 1; 2 ]; edges = [ 1, 2 ] }))
  ; tc "86 degree / sort_by_degree / coloring" (fun () ->
      check int "grau de f" 3 (P86.degree example_graph 'f');
      check int "grau de d" 0 (P86.degree example_graph 'd');
      let sorted = P86.sort_by_degree example_graph in
      check (list char) "todos os nós" (sort example_graph.nodes) (sort sorted);
      let degs = List.map (P86.degree example_graph) sorted in
      check
        bool
        "graus decrescentes"
        true
        (degs = List.sort (fun a b -> compare b a) degs);
      let col = P86.coloring example_graph in
      check
        (list char)
        "todos coloridos"
        (sort example_graph.nodes)
        (sort (List.map fst col));
      check
        bool
        "adjacentes com cores diferentes"
        true
        (List.for_all
           (fun (a, b) -> List.assoc a col <> List.assoc b col)
           example_graph.edges);
      check int "3 cores" 3 (List.length (sort_uniq (List.map snd col))))
  ; tc "87 dfs_fold" (fun () ->
      let g =
        P87.M.of_adjacency
          [ 'u', [ 'v'; 'x' ]
          ; 'v', [ 'y' ]
          ; 'w', [ 'z'; 'y' ]
          ; 'x', [ 'v' ]
          ; 'y', [ 'x' ]
          ; 'z', [ 'z' ]
          ]
      in
      let dfs n = List.rev (P87.M.dfs_fold g n (fun acc c -> c :: acc) []) in
      check (list char) "a partir de u" [ 'u'; 'v'; 'y'; 'x' ] (dfs 'u');
      check (list char) "a partir de w" [ 'w'; 'z'; 'y'; 'x'; 'v' ] (dfs 'w'))
  ; tc "88 connected_components" (fun () ->
      check
        (list (list char))
        "exemplo"
        [ [ 'b'; 'c'; 'f'; 'k' ]; [ 'd' ]; [ 'g'; 'h' ] ]
        (sort (List.map sort (P88.connected_components example_graph)));
      check
        int
        "conexo"
        1
        (List.length (P88.connected_components spanning_graph)))
  ; tc "89 is_bipartite" (fun () ->
      check bool "com triângulo" false (P89.is_bipartite example_graph);
      check bool "cubo" true (P89.is_bipartite cube);
      check
        bool
        "árvore"
        true
        (P89.is_bipartite
           { nodes = [ 1; 2; 3; 4 ]; edges = [ 1, 2; 1, 3; 3, 4 ] });
      check
        bool
        "ciclo ímpar"
        false
        (P89.is_bipartite
           { nodes = [ 1; 2; 3; 4; 5 ]
           ; edges = [ 1, 2; 2, 3; 3, 4; 4, 5; 5, 1 ]
           }))
  ; slow "90 k_regular" (fun () ->
      let valid n k g =
        sort_uniq g.nodes = List.init n (fun i -> i + 1)
        && List.for_all (fun x -> List.length (neighbours g x) = k) g.nodes
      in
      let gs = P90.k_regular 6 3 in
      check int "3-regulares com 6 nós" 2 (List.length gs);
      check bool "são 3-regulares" true (List.for_all (valid 6 3) gs);
      check
        bool
        "não isomorfos"
        false
        (match gs with
         | [ a; b ] -> P85.isomorphic a b
         | _ -> true);
      check int "3-regulares com 4 nós" 1 (List.length (P90.k_regular 4 3));
      check int "3-regulares com 5 nós" 0 (List.length (P90.k_regular 5 3)))
  ]
;;

(* ======================================================================== *)
(* Diversos                                                                 *)
(* ======================================================================== *)

let valid_queens n qs =
  List.length qs = n
  && sort qs = List.init n (fun i -> i + 1)
  &&
  let indexed = List.mapi (fun c r -> c, r) qs in
  List.for_all
    (fun (c1, r1) ->
       List.for_all
         (fun (c2, r2) -> c1 = c2 || abs (c1 - c2) <> abs (r1 - r2))
         indexed)
    indexed
;;

let is_knight_move (x1, y1) (x2, y2) =
  let dx = abs (x1 - x2)
  and dy = abs (y1 - y2) in
  (dx = 1 && dy = 2) || (dx = 2 && dy = 1)
;;

let rec valid_tour = function
  | a :: (b :: _ as rest) -> is_knight_move a b && valid_tour rest
  | _ -> true
;;

let valid_von_koch g numbering =
  let n = List.length g.nodes in
  sort (List.map fst numbering) = sort g.nodes
  && sort (List.map snd numbering) = List.init n (fun i -> i + 1)
  && sort
       (List.map
          (fun (a, b) -> abs (List.assoc a numbering - List.assoc b numbering))
          g.edges)
     = List.init (n - 1) (fun i -> i + 1)
;;

(* Avaliação exata (racionais como pares num/den) para o problema 94. *)
let rec eval_expr = function
  | P94.Const n -> Some (n, 1)
  | P94.Binop (op, a, b) ->
    (match eval_expr a, eval_expr b with
     | Some (n1, d1), Some (n2, d2) ->
       (match op with
        | P94.Add -> Some ((n1 * d2) + (n2 * d1), d1 * d2)
        | P94.Sub -> Some ((n1 * d2) - (n2 * d1), d1 * d2)
        | P94.Mul -> Some (n1 * n2, d1 * d2)
        | P94.Div -> if n2 = 0 then None else Some (n1 * d2, d1 * n2))
     | _ -> None)
;;

let rec expr_numbers = function
  | P94.Const n -> [ n ]
  | P94.Binop (_, a, b) -> expr_numbers a @ expr_numbers b
;;

let valid_equation input (lhs, rhs) =
  expr_numbers lhs @ expr_numbers rhs = input
  &&
  match eval_expr lhs, eval_expr rhs with
  | Some (n1, d1), Some (n2, d2) -> n1 * d2 = n2 * d1
  | _ -> false
;;

(* Validação de palavras cruzadas: formato preservado e cada "site"
   (sequência horizontal/vertical de 2+ casas) contém uma palavra, usando
   cada palavra exatamente uma vez. *)
let valid_crossword words framework result =
  let get rows r c =
    match List.nth_opt rows r with
    | Some row when c < String.length row -> row.[c]
    | _ -> ' '
  in
  let same_shape =
    List.length framework = List.length result
    && List.for_all2
         (fun f r ->
            String.length f = String.length r
            && List.for_all
                 (fun i ->
                    match f.[i] with
                    | ' ' -> r.[i] = ' '
                    | '.' -> r.[i] <> ' ' && r.[i] <> '.'
                    | ch -> r.[i] = ch)
                 (List.init (String.length f) Fun.id))
         framework
         result
  in
  let runs cells =
    let flush acc cur = if String.length cur >= 2 then cur :: acc else acc in
    let acc, cur =
      List.fold_left
        (fun (acc, cur) ch ->
           if ch = ' ' then flush acc cur, "" else acc, cur ^ String.make 1 ch)
        ([], "")
        cells
    in
    flush acc cur
  in
  let height = List.length result in
  let width = List.fold_left (fun m r -> max m (String.length r)) 0 result in
  let horizontal =
    List.concat_map
      (fun row -> runs (List.init (String.length row) (String.get row)))
      result
  in
  let vertical =
    List.concat_map
      (fun c -> runs (List.init height (fun r -> get result r c)))
      (List.init width Fun.id)
  in
  same_shape && sort (horizontal @ vertical) = sort words
;;

let misc_tests =
  let open Alcotest in
  [ tc "91 queens_positions" (fun () ->
      check
        (list (list int))
        "4 rainhas"
        [ [ 2; 4; 1; 3 ]; [ 3; 1; 4; 2 ] ]
        (sort (P91.queens_positions 4));
      let s8 = P91.queens_positions 8 in
      check int "8 rainhas" 92 (List.length s8);
      check bool "soluções válidas" true (List.for_all (valid_queens 8) s8))
  ; tc "92 jump" (fun () ->
      check
        (list (pair int int))
        "canto"
        [ 2, 3; 3, 2 ]
        (sort (P92.jump 8 (1, 1)));
      check int "centro" 8 (List.length (P92.jump 8 (4, 4))))
  ; slow "92 knights_tour" (fun () ->
      check
        (option (list (pair int int)))
        "1x1"
        (Some [ 1, 1 ])
        (P92.knights_tour 1 (1, 1));
      check
        (option (list (pair int int)))
        "3x3"
        None
        (P92.knights_tour 3 (1, 1));
      match P92.knights_tour 5 (1, 1) with
      | None -> fail "5x5 tem solução a partir de (1, 1)"
      | Some tour ->
        check int "25 casas" 25 (List.length tour);
        check int "sem repetição" 25 (List.length (sort_uniq tour));
        check (pair int int) "começa no início" (1, 1) (List.hd tour);
        check bool "movimentos de cavalo" true (valid_tour tour))
  ; tc "93 von_koch" (fun () ->
      let trees =
        [ ( "caminho"
          , { nodes = [ 'a'; 'b'; 'c'; 'd' ]
            ; edges = [ 'a', 'b'; 'b', 'c'; 'c', 'd' ]
            } )
        ; ( "estrela"
          , { nodes = [ 'a'; 'b'; 'c'; 'd'; 'e' ]
            ; edges = [ 'a', 'b'; 'a', 'c'; 'a', 'd'; 'a', 'e' ]
            } )
        ; ( "7 nós"
          , { nodes = [ 'a'; 'b'; 'c'; 'd'; 'e'; 'f'; 'g' ]
            ; edges =
                [ 'd', 'a'; 'd', 'g'; 'a', 'c'; 'a', 'b'; 'a', 'e'; 'e', 'f' ]
            } )
        ]
      in
      List.iter
        (fun (name, g) ->
           match P93.von_koch g with
           | None -> fail (name ^ ": deveria ter solução")
           | Some numbering -> check bool name true (valid_von_koch g numbering))
        trees)
  ; slow "94 puzzle" (fun () ->
      let input = [ 2; 3; 5; 7; 11 ] in
      let eqs = P94.puzzle input in
      check bool "encontra soluções" true (eqs <> []);
      check bool "todas corretas" true (List.for_all (valid_equation input) eqs);
      check
        bool
        "1 = 1"
        true
        (P94.puzzle [ 1; 1 ] = [ P94.Const 1, P94.Const 1 ]);
      check int "1 = 2 impossível" 0 (List.length (P94.puzzle [ 1; 2 ])))
  ; tc "95 full_words" (fun () ->
      check string "175" "one-seven-five" (P95.full_words 175);
      check string "0" "zero" (P95.full_words 0);
      check string "23" "two-three" (P95.full_words 23))
  ; tc "96 identifier" (fun () ->
      check bool "longo" true (P96.identifier "this-is-a-long-identifier");
      check bool "com dígitos" true (P96.identifier "a1-b2");
      check bool "termina em -" false (P96.identifier "this-ends-in-");
      check bool "dois hífens" false (P96.identifier "two--hyphens");
      check bool "começa com -" false (P96.identifier "-dash");
      check bool "começa com dígito" false (P96.identifier "1abc");
      check bool "vazio" false (P96.identifier ""))
  ; tc "97 sudoku" (fun () ->
      let puzzle =
        [ [ 0; 0; 4; 8; 0; 0; 0; 1; 7 ]
        ; [ 6; 7; 0; 9; 0; 0; 0; 0; 0 ]
        ; [ 5; 0; 8; 0; 3; 0; 0; 0; 4 ]
        ; [ 3; 0; 0; 7; 4; 0; 1; 0; 0 ]
        ; [ 0; 6; 9; 0; 0; 0; 7; 8; 0 ]
        ; [ 0; 0; 1; 0; 6; 9; 0; 0; 5 ]
        ; [ 1; 0; 0; 0; 8; 0; 3; 0; 6 ]
        ; [ 0; 0; 0; 0; 0; 6; 0; 9; 1 ]
        ; [ 2; 4; 0; 0; 0; 1; 5; 0; 0 ]
        ]
      in
      let solution =
        [ [ 9; 3; 4; 8; 2; 5; 6; 1; 7 ]
        ; [ 6; 7; 2; 9; 1; 4; 8; 5; 3 ]
        ; [ 5; 1; 8; 6; 3; 7; 9; 2; 4 ]
        ; [ 3; 2; 5; 7; 4; 8; 1; 6; 9 ]
        ; [ 4; 6; 9; 1; 5; 3; 7; 8; 2 ]
        ; [ 7; 8; 1; 2; 6; 9; 4; 3; 5 ]
        ; [ 1; 9; 7; 5; 8; 2; 3; 4; 6 ]
        ; [ 8; 5; 3; 4; 7; 6; 2; 9; 1 ]
        ; [ 2; 4; 6; 3; 9; 1; 5; 7; 8 ]
        ]
      in
      check
        (option (list (list int)))
        "exemplo"
        (Some solution)
        (P97.sudoku puzzle);
      let impossible =
        [ 1; 2; 3; 4; 5; 6; 7; 8; 0 ]
        :: [ 0; 0; 0; 0; 0; 0; 0; 0; 9 ]
        :: List.init 7 (fun _ -> List.init 9 (fun _ -> 0))
      in
      check
        (option (list (list int)))
        "sem solução"
        None
        (P97.sudoku impossible))
  ; tc "98 nonogram" (fun () ->
      let rows =
        [ [ 3 ]
        ; [ 2; 1 ]
        ; [ 3; 2 ]
        ; [ 2; 2 ]
        ; [ 6 ]
        ; [ 1; 5 ]
        ; [ 6 ]
        ; [ 1 ]
        ; [ 2 ]
        ]
      in
      let cols =
        [ [ 1; 2 ]; [ 3; 1 ]; [ 1; 5 ]; [ 7; 1 ]; [ 5 ]; [ 3 ]; [ 4 ]; [ 3 ] ]
      in
      let grid =
        List.map
          (fun s ->
             List.init (String.length s) (fun i ->
               if s.[i] = 'X' then P98.X else P98.Empty))
          [ ".XXX...."
          ; "XX.X...."
          ; ".XXX..XX"
          ; "..XX..XX"
          ; "..XXXXXX"
          ; "X.XXXXX."
          ; "XXXXXX.."
          ; "....X..."
          ; "...XX..."
          ]
      in
      let to_string = function
        | None -> "None"
        | Some g ->
          String.concat
            "\n"
            (List.map
               (fun r ->
                  String.concat
                    ""
                    (List.map
                       (function
                         | P98.X -> "X"
                         | P98.Empty -> ".")
                       r))
               g)
      in
      check
        string
        "exemplo"
        (to_string (Some grid))
        (to_string (P98.solve rows cols));
      check
        string
        "sem solução"
        "None"
        (to_string (P98.solve [ [ 1 ] ] [ [ 1 ]; [ 1 ] ])))
  ; tc "99 crossword" (fun () ->
      let words = [ "cat"; "cup"; "toe"; "pie" ] in
      let fw = [ "..."; ". ."; "..." ] in
      (match P99.solve words fw with
       | None -> fail "deveria ter solução"
       | Some r -> check bool "válida" true (valid_crossword words fw r));
      let fw_fixed = [ "..t"; ". ."; "..." ] in
      check
        (option (list string))
        "com letra pré-definida"
        (Some [ "cat"; "u o"; "pie" ])
        (P99.solve words fw_fixed);
      check
        (option (list string))
        "sem solução"
        None
        (P99.solve [ "cat"; "dog"; "emu"; "fox" ] fw))
  ]
;;

let () =
  Alcotest.run
    "OCaml 99 Problems"
    [ "Listas", lists_tests
    ; "Aritmética", arithmetic_tests
    ; "Lógica e códigos", logic_tests
    ; "Árvores binárias", binary_tree_tests
    ; "Árvores multiárias", mult_tree_tests
    ; "Grafos", graph_tests
    ; "Diversos", misc_tests
    ]
;;
