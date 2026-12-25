-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

/-!
# Slack bound tactic for the tensor-network diagonal

Implementation: the two passes `proveIneq`, direct and log, recursively
construct certificates for coarse upper bounds on the LHS and lower bounds
on the RHS. Bounds in direct mode are single monomials `c*T^t*B(b)*N^n`;
in log mode two to the power of such a monomial. See `Cert`, `G`.
The `derive` procedure handles operations on naturals (shallow pattern
matching plus unfolding), whole constant subexpressions where needed, and
`Scale` projections. Also provided are hints on compound expressions or
variables. The output is an ordinary proof term, using in particular the
monomial comparison rules in BoundCore.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore












































end OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
