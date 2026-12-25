-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.EllipticRank.XTR.Tape

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA

namespace HX.Obj.Flag
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Integrated excess square beyond r (sum of both signs). -/
def excess (X Y : V.Flag) (r : G.R) : G.R :=
  X.tail Y (-r) ^ 2 + Y.tail X (-r) ^ 2
theorem legal_excess : Legal (@excess G κ C) := by unfold excess; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_add J_3)
                                                     (Plot.app (Scale.legal_pow 2 J_3) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tail J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                     (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                     (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Scale.legal_neg J_3) ‹Plot x_3›))))
                                                     (Plot.app (Scale.legal_pow 2 J_3) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tail J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Scale.legal_neg J_3) ‹Plot x_3›)))

end HX.Obj.Flag

namespace XTR

/-- Rectangles toggling disjoint blocks; cyclic order. -/
def Rect {U : Obj.{0}} (a b c d : HFinset U) : Prop :=
  ∀ i : U,
    ((i ∈ a ↔ i ∈ b) ∧ (i ∈ c ↔ i ∈ d)) ∨
    ((i ∈ a ↔ i ∈ d) ∧ (i ∈ c ↔ i ∈ b))

variable {U : Obj.{0}} [HFinite U]

@[simp] theorem mem_oppSet {i : U} {a : HFinset U} : i ∈ oppSet a ↔ i ∉ a := by
  unfold oppSet
  (suffices q0 : ∀ {U : Type} {a : Finset U} [inst : Finite U] {i : U}, i ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, U⟩, a⟩, inst⟩) ↔ i ∉ a from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q16 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset U) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) a
      have q19 := @oppSet._proof_2 _ qi1 a
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage a q5) =>
        have q7 := (Transfer.tr_fact (IsHFinite U) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ U _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ U q2 q3 q4))) :); have q33 := (fun
        (q8 : Reidx q4.stage) (q9 : ∀ (i : ShelfModel.Sample), Finite (q2 (q4.run (q8.run i)))) => have q31 := (fun (q10 : Reidx q8.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q8.run (q10.run i)))) (q12 : Rep q10.stage i q11) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q4.run (q8.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q10) :);
        have q15 := (fun (q14 : ShelfModel.Sample) => q9 (q10.run q14) :); have q17 := (@Transfer.Prog.models_assumeProof q10.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _ q16 qi1 (fun i => ⟨⟨PUnit.unit, q2
        (q4.run (q8.run (q10.run i)))⟩, q5 (q8.run (q10.run i))⟩) q15 (@Transfer.Prog.models_push _ _ _ _ _ a _ _ q13 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q5 q6 q8) q10)) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (@oppSet._proof_2 _ qi1 a) _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset U) _ (Transfer.Prog.read { ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2 // Finite ρ.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2 // Finite ρ.1.2 }) => Finset ρ.1.1.2) (fun (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2 // Finite ρ.1.2 }) => Set.Finite.toFinset (oppSet._proof_1 ρ))
        (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) => Finite ρ.1.2) (HFinite U) q16 qi1) (HFinset U) q19) _ (fun i => Set.Finite.toFinset (oppSet._proof_1
        ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q10.run i)))⟩, q5 (q8.run (q10.run i))⟩, q9 (q10.run i)⟩)) q13 q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ i _ q11 q20 q12 :); have q22 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset U) _ a _ (fun i => q5 (q8.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q6 q8) q10) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ i _ q11 q23 q12 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q24 :); have q26 := (Transfer.tr_iff _ _ _ _ q22 (Transfer.tr_not _ _ q25) :);
        have q29 := (fun (q27 : ShelfModel.Sample) => @q0 _ (q5 (q8.run (q10.run q27))) (q9 (q10.run q27)) (q11 q27) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q26 q29) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q4) q8) q31 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q7 q33 :) :); (Transfer.discharge _ _ (HFinset U) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ U _ q2
        (@Transfer.Prog.models_empty q1) q3)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q36 :)
      exact Transfer.doneClose _ _ q38); rename_i qc0; clear U qc0 mem_oppSet i a; intro U a _ i); simp

@[simp] theorem oppSet_oppSet (a : HFinset U) : oppSet (oppSet a) = a := HFinset.ext (by simp)

theorem rect_oppSet (a b : HFinset U) : Rect a b (oppSet a) (oppSet b) := by
  intro i; simp; tauto

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}
variable {I : Obj.{0}} [HFinite I] [Nonempty I]

/-- Ensemble quad flatness at tier T with mass normalized against the number m. -/
def Flat (T : Scale) (m : G.R) {W : I → C.Obj}
    (X : ∀ (_ : HFinset U) (i : I), (W i).Flag) : Prop :=
  ∀ ⦃a b c d⦄, Rect a b c d →
    T.Tiny (ravg (fun i => (X a i).quadGap (X b i) (X c i) (X d i)) / m).val

end XTR
end OAI.NumberTheory.RankCircuits
