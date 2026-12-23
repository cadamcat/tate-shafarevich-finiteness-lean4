# Verification record

Checks for release v1.0.0, run on 23 December 2026 on an Intel Core i7-12700K desktop (Linux under WSL 2, 18 threads) with Lean 4.33.1, Mathlib v4.33.1 (`0df444a360eaa60ab8c11dca51a86af692955474`) and formal-conjectures `e04cc601840dd7a37f89b821a67f3a9e3c38d9c3`. MathDB's frozen module is from mathdb-lean/problems `a112aa3920fb2ca51721c59b0fb85732c340fe72`, `problems/355259`.

| Check | Result |
| --- | --- |
| MathDB module | `FtpEvalBench.Sun_TateShafarevich`, unmodified; SHA-256 prefix `d67c2a656e529dfa` = MathDB's `target_hash` |
| `lake build Submission` in one project with MathDB's genuine module (the port's working tree, identical sources) | exit 0, 14,553 Lake jobs |
| `#print axioms Submission.solution` | `[propext, Classical.choice, Quot.sound]` |
| `Problem.Target.{0}`, `.{3}` and `.{v}` from `Submission.solution` | accepted |
| Source scan of every file `Submission` imports (5,608 OpenAI files, the bridge) | no `sorry`, `axiom`, `opaque`, `native_decide`, `#eval`/`run_cmd`-style commands, `import Lean`, or line beginning with `constant`; no lakefile options |

Not run: Comparator, `leanchecker --fresh`.

## Controls

- MathDB's `Challenge.lean`, the statement proved by `sorry`, reports `sorryAx` for `Submission.solution`.

## Not checked by MathDB's rules as published

The library still defines custom syntax and tactics (55 declarations) and registers trace classes with `initialize`; two definitions carry `implemented_by` (compiled code for the sealed constants `pow2Aux` and `sealImpl`, which do not affect the kernel). MathDB's published rules do not mention these.
