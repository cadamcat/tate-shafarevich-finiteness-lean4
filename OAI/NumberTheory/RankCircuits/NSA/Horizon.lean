-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.RankCircuits.NSA.Sequences

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

def horizonN : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => max (delta% ρ.2) (horizonCount (delta% ρ.2))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty idx) (fixed ℕ) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 idx q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => max ρ.2 (horizonCount ρ.2)) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
                          exact Transfer.doneClose _ _ q8))

def underN (δ b : ℕˢ) (n : ℕ) : Prop := Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => (delta% (delta% ρ.1).2) ≤ (delta% ρ.2) ^ n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty b) δ)

class Testable (A : Obj) : Prop where
  finite : HFinite A
  card : ∃ n : ℕ, underN horizonN (hcard A) n

/-- Plot indices: testable types in a common universe. -/
structure Probe where
  obj : Obj.{3}
  test : Testable obj

attribute [coe] Probe.obj
instance : Coe Probe Obj := ⟨Probe.obj⟩
instance : CoeSort Probe (Type 3) := ⟨fun I => I.obj.El⟩
attribute [instance] Probe.test

end OAI.NumberTheory.RankCircuits.NSA
