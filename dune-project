(lang dune 3.25)

(name problems)

(generate_opam_files true)

(source
 (github alinespereira/ocaml-99-problems))

(authors "line.asramos@gmail.com")

(maintainers "line.asramos@gmail.com")

(package
 (name problems)
 (synopsis "Soluções para os OCaml 99 Problems")
 (description
  "Implementações dos exercícios de https://ocaml.org/exercises usando Core, com testes em Alcotest.")
 (depends
  (ocaml
   (>= 5.0))
  dune
  (core
   (>= v0.17))
  (ppx_jane
   (>= v0.17))
  (alcotest :with-test))
 (tags
  (exercises "99 problems" core alcotest)))

; See the complete stanza docs at https://dune.readthedocs.io/en/stable/reference/dune-project/index.html
