-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

/-!
Sparse vectors and sparse polynomials (for the `cash` tactic).

Keys for monomials use Kronecker encoding, with a linear hash and degree in the low bits.
Enables cheap multiplication in solver, also multiplying by a
monomial just permutes the trie.

Invariants below assume total degree stays within 2^31; clients using user-supplied
exponents should leave lots of headroom. Of course not trusted; even for the
normalization proofs we use ordinary multiplication, no arithmetic with these keys.
-/










































