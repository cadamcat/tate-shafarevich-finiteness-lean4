[English](README.md) | [简体中文](README_zh.md)

# tate-shafarevich-finiteness-lean4

A Lean 4 proof that the Tate–Shafarevich group of every elliptic curve over every number field is finite, stated exactly as MathDB's frozen formal statement for problem [355259](https://mathdb.com/p/355259).

- **Author:** Yao Xu ([@cadamcat](https://github.com/cadamcat)); see [authorship and attribution](AUTHORS.md).
- **Mathematics and formal proof of the main theorem:** OpenAI, *Finiteness of Tate–Shafarevich groups of abelian varieties over number fields* (19 December 2026), and its Lean formalization in [openai/math](https://github.com/openai/math), which proves the theorem for abelian varieties given as group schemes (`SAV.main`). This repository connects that theorem to MathDB's statement for Weierstrass elliptic curves and moves the proof to Lean 4.33.1 and Mathlib v4.33.1, the environment MathDB checks submissions in.
- Developed with AI assistance; all proofs are verified by the Lean 4 kernel.

## Main result

`Submission.solution : Problem.Target`, in [Submission.lean](Submission.lean).

`Problem.Target` is declared in MathDB's frozen module `FtpEvalBench.Sun_TateShafarevich` ([mathdb-lean/problems](https://github.com/mathdb-lean/problems) at `a112aa3920fb2ca51721c59b0fb85732c340fe72`, `problems/355259`). MathDB supplies that module when it checks a submission; it is not copied here, and [scripts/verify.sh](scripts/verify.sh) fetches it. It asserts: for every number field `K`, in every universe, and every Weierstrass curve `W` over `K` that is elliptic, `W.tateShafarevich` is finite, where the Tate–Shafarevich group is the kernel of the restriction maps from the first continuous Galois cohomology of the geometric points of `W` to that over the completions of `K` at all places.

The final theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. No proof in the repository uses `sorry` or an added axiom.

## The bridge

OpenAI's theorem concerns `SAV.AbVar k`, an abelian variety over a number field `k` in `Type` given as a proper, geometrically integral group object in schemes over `Spec k`, with its own Tate–Shafarevich group. [ShaBridge/](ShaBridge) (889 lines) derives MathDB's statement from it:

- a number field in any universe is isomorphic to one in `Type`, and finiteness of the Tate–Shafarevich group is carried along the isomorphism (`Descent`, `Transport`);
- a Weierstrass elliptic curve becomes an `SAV.AbVar` through the projective Weierstrass group scheme of OpenAI's library, with a Galois-equivariant isomorphism between its points and the affine points of the curve (`Points`);
- the local conditions at infinite and finite places are compared through the maps between completions, and cohomology classes are handled through crossed homomorphisms so that groups in different universes can be compared (`Cocycle`, `Galois`, `Places`);
- `Main` injects MathDB's Tate–Shafarevich group into OpenAI's, which is finite.

## Build and verify

Requirements: Git, curl and [elan](https://github.com/leanprover/elan), with `lake` on `PATH`. Run from the repository root:

```sh
lake exe cache get
./scripts/verify.sh
```

The first command fetches the compiled Mathlib cache; `lake build` then builds OpenAI's library alone. The bridge and `Submission.lean` import MathDB's frozen module, so they are built by the script. The script fetches MathDB's frozen module and its `Challenge.lean` at the pinned commit and checks their hash against MathDB's `target_hash`. It then builds `Submission.lean` against them in a check project under `.verify/`, which also requires formal-conjectures `e04cc601` (same Mathlib), and prints the axioms of `Submission.solution` ([Verification/Axioms.lean](Verification/Axioms.lean)). It fails on a hash mismatch, on `sorryAx` or on any axiom other than the three above, and when MathDB's `Challenge.lean` (the statement proved by `sorry`) does not show `sorryAx`.

The check project compiles the 5,608 OpenAI modules, the bridge and MathDB's module (about 14,550 Lake jobs, Mathlib included). The checks of releases v1.0.0 and v1.1.0 are recorded in [docs/verification.md](docs/verification.md). A full build of v1.1.0 took about 50 minutes on a desktop with 6 parallel processes; single files need up to about 8 GB of memory.

## Layout

| Path | Content |
| --- | --- |
| [Submission.lean](Submission.lean) | `Submission.solution : Problem.Target` |
| [ShaBridge/](ShaBridge) | the bridge from OpenAI's theorem to MathDB's statement |
| [OAI/](OAI) | the 5,608 modules of OpenAI's proof that the bridge imports ([list](Verification/oai-files.txt)), 2,873 of them changed and one added (see below) |
| [BACKPORT.patch](BACKPORT.patch) | the changes of release v1.0.0 (the move to Lean 4.33.1) against OpenAI's sources at `25d68c07`; the changes of v1.1.0 are the difference between the tags `v1.0.0` and `v1.1.0` |

OpenAI's library is written for Lean 4.34.1 and a later Mathlib. Most changes undo renames: Lean 4.34 core lemmas (`ite_eq_left` → `if_pos` and similar, about 1,600 uses) and Mathlib names and module paths that changed after v4.33.1. A few proofs are adapted to Mathlib API changes (`List.TFAE.out` indexing, `MvPolynomial.coeff`, signature changes) and to elaboration differences (`convert`, `filter_upwards`); the one new file, `OAI/Compat/Mathlib433.lean`, adds Mathlib's later `@[gcongr high]` attribute to `Nat.pow_le_pow_right`. The eleven `opaque` constants, which MathDB does not accept, become irreducible definitions with value `Classical.choice …`, with the same names and types. No theorem statement changes, except that five internal lemmas in `OAI/NumberTheory/RankCircuits/Analytic/Zeta/` now carry the section's `[NumberField K]` hypothesis, which Lean 4.33.1 cannot omit, and OpenAI's own abbreviation `MvPolynomial.coeff` is removed in favour of Mathlib's identical definition. Every changed file says so in its first lines. In addition, MathDB builds a submission without its lakefile and scans the sources: no file depends on lakefile options, no file uses `opaque`, and no line begins with the word `constant`.

## Version 1.1.0: no metaprogramming

MathDB refuses a submission whose imported files define syntax, macros or elaborators, run code while compiling, or declare a `partial def`, so OpenAI's proof as published cannot be checked there. Its library proves many steps with its own tactics, written as elaborators and decision procedures, and with helper syntax: in v1.0.0, 138 of the imported files contain such metaprogramming (76 custom keywords), and 68 files contain 142 `partial def`s. Release v1.1.0 removes all of it. Each of about 25,000 uses of the custom tactics and syntax (the most frequent: `legal` about 5,700, `standardize` 4,100, `trop` 3,200, `cash` 2,400) is replaced by the proof it produced, written as a script of standard Lean and Mathlib tactics or as an explicit proof term. The tactics, their syntax, the code they run and the partial definitions are deleted; 2,463 files change against v1.0.0, and more than 80 modules that contained only such code are now empty. No file that `Submission` imports defines syntax or runs code while compiling. Plain `notation` declarations remain (346 in 187 files); they only abbreviate terms.

The statements keep their meaning. Two kinds of change in form: default arguments that a custom tactic filled in (`:= by legal` and similar) are now written out at each use, and values that a custom term notation computed are written as explicit terms. Compared constant by constant with the v1.0.0 build, 48 constants differ in form (7 types, 41 values), and the Lean kernel checks that each is definitionally equal to its v1.0.0 form. No theorem of v1.0.0 is missing.

The explicit proofs make the sources much larger: about 640 MB (v1.0.0: 38 MB), with the largest file 8.4 MB.

See [THIRD_PARTY.md](THIRD_PARTY.md) for the sources and their licenses.
