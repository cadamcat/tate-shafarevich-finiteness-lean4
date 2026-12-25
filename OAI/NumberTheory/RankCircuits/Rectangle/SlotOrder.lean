-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Square.Stamp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Slot

instance : PartialOrder Slot where
  lt s t := Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Stamp) × Stamp) (fun ρ => (delta% (delta% ρ.1).2) ≤ (delta% ρ.2) ∧ ¬(delta% ρ.2) ≤ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stamp) (fun ρ => Stamp)
    (fixed Stamp) (Transfer.Prog.push PUnit.{1} (fun ρ => Stamp) (fixed Stamp) Transfer.Prog.empty s) t)
  lt_iff_le_not_ge s t := by
    (suffices q0 : ∀ (s t : Stamp), s ≤ t ∧ ¬t ≤ s ↔ s ≤ t ∧ ¬t ≤ s from (by
        set_option backward.isDefEq.respectTransparency false in
        have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q17 := (fun (q4 : ShelfModel.Sample → Stamp) (q5 : Rep q1 t q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ q4 q6 q5 :);
          have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ∧ ¬ρ.2 ≤ ρ.1.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ q4 (@Transfer.Prog.models_empty q1) q5 :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2 q9 q3 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q7 :); have q13 := (Transfer.tr_and _ _ _ _ q12 (Transfer.tr_not _ _ q11) :); have q15 := (fun (q14 : ShelfModel.Sample) => q0 (q2 q14) (q4 q14) :); have q16 := (Transfer.finish _ _
          (Transfer.tr_iff _ _ _ _ q8 q13) q15 :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q19 :)
        exact Transfer.doneClose _ _ q21); clear s t; intro s t)
    rfl
  le_refl s := by simp [le_def, HB.subset]
  le_trans := by
    simp only [le_def, HB.subset]
    intro s t u h g
    exact ⟨⟨g.1.1.trans h.1.1, h.1.2.trans g.1.2⟩, h.2.trans g.2⟩
  le_antisymm := by
    simp only [le_def, HB.subset]
    intro s t h g
    exact ext (HB.ext (g.1.1.antisymm h.1.1) (h.1.2.antisymm g.1.2)) (h.2.antisymm g.2)

end Slot
end OAI.NumberTheory.RankCircuits.Square
