-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Tally.Basic

public section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine

/-- To get templates for field operation expressions in one shot. -/
structure Kit (K : Type*) where
  add : K → K → K
  sub : K → K → K
  mul : K → K → K
  div : K → K → K
  neg : K → K
  inv : K → K
  zero : K
  one : K
  pow : K → Nat → K
  two : Nat

abbrev kit (K : Type*) [Field K] : Kit K :=
  ⟨HAdd.hAdd, HSub.hSub, HMul.hMul, HDiv.hDiv, Neg.neg, Inv.inv, 0, 1, HPow.hPow, 2⟩



























































end OAI.NumberTheory.RankCircuits.Tally.Engine
