-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.HeckeWeil.Flats.Oom.Arithmetic

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom



public theorem eq_bwd (x y : ℕ) : y = x → x = y := Eq.symm
public theorem eq_le (x y : ℕ) : x = y → x ≤ y := le_of_eq









-- True in the result: LHS is the ≤ side. False for flipped notation (≥,>).




















end OAI.NumberTheory.HeckeWeil.Flats.Oom
