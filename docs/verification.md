# Verification record

## Release v1.1.0 and v1.1.1

v1.1.1 differs from v1.1.0 only in three modules that no longer enable `autoImplicit`, which MathDB refuses; the whole closure was rebuilt and the checks below repeated. Checks run on 25 December 2026 on an Apple Mac (macOS, 6 parallel processes) with Lean 4.33.1, Mathlib v4.33.1 (`0df444a360eaa60ab8c11dca51a86af692955474`) and formal-conjectures `e04cc601840dd7a37f89b821a67f3a9e3c38d9c3`, against MathDB's unmodified frozen module (mathdb-lean/problems `a112aa3920fb2ca51721c59b0fb85732c340fe72`, `problems/355259`).

| Check | Result |
| --- | --- |
| `lake build Submission` in one project with MathDB's genuine module (the port's working tree, identical sources) | exit 0, 14,553 Lake jobs |
| `#print axioms Submission.solution` | `[propext, Classical.choice, Quot.sound]` |
| Control: MathDB's `Challenge.lean` (the statement proved by `sorry`) | reports `sorryAx` |
| Source scan of the 5,608 OpenAI files, the bridge and `Submission.lean`, comments and strings removed | no `syntax`, `macro`, `macro_rules`, `elab`, `elab_rules`, `initialize`, `register_*`, `meta`, `partial def`, `import Lean`, `#eval`/`run_cmd`-style command, `implemented_by`, `native_decide`, `sorry`, `axiom`, `opaque`, or line beginning with `constant` |
| Compiled scan | no axiom and no opaque constant in the closure |
| `autoImplicit` (v1.1.1) | no file enables it; the option is removed at its four places (three modules), and the two definitions in `NSA/Internal.lean` that relied on it now declare their universe `u_1` explicitly |
| Statements against the v1.0.0 build | 48 constants differ in form (7 types, 41 values); the kernel checks each definitionally equal to its v1.0.0 form; no theorem missing |

Not run: Comparator, `leanchecker --fresh`, and a from-scratch build of the published tree with [scripts/verify.sh](../scripts/verify.sh). MathDB builds the submission itself.

## Release v1.0.0

Checks for release v1.0.0, run on 23 December 2026 on an Intel Core i7-12700K desktop (Linux under WSL 2, 18 threads) with Lean 4.33.1, Mathlib v4.33.1 (`0df444a360eaa60ab8c11dca51a86af692955474`) and formal-conjectures `e04cc601840dd7a37f89b821a67f3a9e3c38d9c3`. MathDB's frozen module is from mathdb-lean/problems `a112aa3920fb2ca51721c59b0fb85732c340fe72`, `problems/355259`.

| Check | Result |
| --- | --- |
| MathDB module | `FtpEvalBench.Sun_TateShafarevich`, unmodified; SHA-256 prefix `d67c2a656e529dfa` = MathDB's `target_hash` |
| `lake build Submission` in one project with MathDB's genuine module (the port's working tree, identical sources) | exit 0, 14,553 Lake jobs |
| `#print axioms Submission.solution` | `[propext, Classical.choice, Quot.sound]` |
| `Problem.Target.{0}`, `.{3}` and `.{v}` from `Submission.solution` | accepted |
| Source scan of every file `Submission` imports (5,608 OpenAI files, the bridge) | no `sorry`, `axiom`, `opaque`, `native_decide`, `#eval`/`run_cmd`-style commands, `import Lean`, or line beginning with `constant`; no lakefile options |

Not run: Comparator, `leanchecker --fresh`.

### Controls

- MathDB's `Challenge.lean`, the statement proved by `sorry`, reports `sorryAx` for `Submission.solution`.

### Not checked by MathDB's rules as published

In v1.0.0 the library still defined custom syntax and tactics (55 declarations), registered trace classes with `initialize`, and two definitions carried `implemented_by`. MathDB refused v1.0.0 for its metaprogramming and `partial def`; release v1.1.0 removes all of these.
