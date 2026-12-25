# Authors and attribution

Yao Xu ([@cadamcat](https://github.com/cadamcat)) is the author and maintainer of this formalization project.

The finiteness of Tate–Shafarevich groups of abelian varieties over number fields was proved by OpenAI in *Finiteness of Tate–Shafarevich groups of abelian varieties over number fields* (19 December 2026), and OpenAI formalized it in Lean in [openai/math](https://github.com/openai/math). This repository does not claim a new mathematical solution. Its contribution is the bridge [ShaBridge/](ShaBridge) from OpenAI's theorem for abelian varieties to MathDB's statement for elliptic curves over number fields, the proof [Submission.lean](Submission.lean) of MathDB's frozen formal statement, the transfer of OpenAI's proof to Lean 4.33.1 and Mathlib v4.33.1 ([BACKPORT.patch](BACKPORT.patch)), and, in release v1.1.0, the replacement of OpenAI's custom tactics and syntax by the proofs they produce.

The author planned, directed and reviewed the work, using AI coding assistants; all proofs and their dependencies are checked by the Lean kernel.

The sources this repository uses, and their licenses, are listed in [THIRD_PARTY.md](THIRD_PARTY.md).
