-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Twist
public import OAI.NumberTheory.EllipticRank.SAM.Ray
public import OAI.NumberTheory.EllipticRank.HX.Tel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open IPred Mask Convolution
variable {I D J : NSA.Obj.{0}} {X Z : C.Obj} {c : Clock G}

/-- Modify a play by phase twist. -/
def reverb (a : Play I D) (w : Ray I) (z : c.Time) : Play I D :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ)) × ℕ) × Fin
    (delta% ρ.2)) × (((delta% (delta% (delta% (delta% ρ.1).1).1).2) → ℝ) → ℕ) × (((delta% (delta% (delta% (delta% ρ.1).1).1).2) → ℝ) → ℕ)) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) × (((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → ℝ) → ℤ)) (fun ρ => ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).2).1), fun y =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).2).2) y + Nat.cast (delta% (delta% ρ.1).2).val * Nat.cast ((delta% (delta% ρ.2).2) y))) (Transfer.Prog.push
    ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ)) × ℕ) × Fin (delta% ρ.2)) (fun ρ =>
    (((delta% (delta% (delta% (delta% ρ.1).1).1).2) → ℝ) → ℕ) × (((delta% (delta% (delta% (delta% ρ.1).1).1).2) → ℝ) → ℕ)) (Ray I) (Transfer.Prog.push
    ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ)) × ℕ) (fun ρ => Fin (delta% ρ.2)) (Clock.Time c) (Transfer.Prog.push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
    (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ)) (Play I D) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty D) I) a) (Clock.N c)) z) w) (Play I D) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       let q8 := Arr I (fixed ℝ)
       have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q55 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q9 (@Transfer.tr_std q1 Type ℝ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i =>
         q5 i → ℝ) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q12 (@Transfer.tr_std q1 Type ℤ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr q8 (fixed ℤ)) _ (fun i => (q5 i → ℝ) → ℤ) q7 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :);
         have q54 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → q2 (q17.run i) × ((q5 (q17.run i) → ℝ) → ℤ)) (q19 : Rep q17.stage a q18) => have q52 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q17.stage (Clock.N c) q20) =>
         have q50 := (fun (q22 : Reidx q17.stage) (q23 : (i : ShelfModel.Sample) → Fin (q20 (q22.run i))) (q24 : Rep q22.stage z q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q17.run (q22.run i)))
         (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q6 q17) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q25 (@Transfer.tr_std q22.stage Type ℝ) :);
         have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q5 (q17.run (q22.run i)) → ℝ)
         (@Transfer.Prog.models_empty q22.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q28 (@Transfer.tr_std q22.stage Type ℕ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q5 (q17.run (q22.run i)) → ℝ) → ℕ) (@Transfer.Prog.models_empty q22.stage) q30 :);
         have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q5 (q17.run (q22.run i)) → ℝ) → ℕ) q31 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q49 := (fun
         (q34 : Reidx q22.stage) (q35 : (i : ShelfModel.Sample) → ((q5 (q17.run (q22.run (q34.run i))) → ℝ) → ℕ) × ((q5 (q17.run (q22.run (q34.run i))) → ℝ) → ℕ)) (q36 : Rep q34.stage w q35) => have q37 := (Transfer.Prog.models_push _
         (fun ρ => Type) q4 _ D _ (fun i => q2 (q17.run (q22.run (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q22) q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
         (fun i => q5 (q17.run (q22.run (q34.run i)))) q37 (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q22) q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Play I D) _ a _ (fun i => q18 (q22.run
         (q34.run i))) q38 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q18 q19 q22) q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q20 (q22.run (q34.run i))) q39 (Rep.reidx
         (Rep.reidx q21 q22) q34) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Clock.Time c) _ z _ (fun i => q23 (q34.run i)) q40 (Rep.reidx q24 q34) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
         ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Ray I) _ w _ q35 q41 q36 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q5 (q17.run (q22.run (q34.run i))) → ℝ)
         (@Transfer.Prog.models_empty q34.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q34.stage) (Rep.reidx
         (Rep.reidx (Rep.reidx q6 q17) q22) q34)) (@Transfer.tr_std _ Type ℝ))) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q43 (@Transfer.tr_std q34.stage Type ℤ) :);
         have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr q8 (fixed ℤ)) _ (fun i => (q5 (q17.run (q22.run (q34.run i))) → ℝ) → ℤ) q37 q45 :);
         have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :); have q48 := (@Transfer.Prog.fits q34.stage
         ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) × ℕ) × Fin ρ.2) × ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (fun ρ => ρ.1.1.1.1.1.2 × ((ρ.1.1.1.1.2 → ℝ) → ℤ)) (fun ρ =>
         (ρ.1.1.1.2.1, fun y => ρ.1.1.1.2.2 y + Nat.cast ρ.1.2.val * Nat.cast (ρ.2.2 y))) (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) × ℕ) × Fin ρ.2) (fun ρ =>
         ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Ray I) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) × ℕ) (fun ρ => Fin ρ.2) (Clock.Time c) (Transfer.Prog.push
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Play I D) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) I) a) (Clock.N c)) z) w) (Play I D) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q22.run (q34.run i)))⟩, q5 (q17.run
         (q22.run (q34.run i)))⟩, q18 (q22.run (q34.run i))⟩, q20 (q22.run (q34.run i))⟩, q23 (q34.run i)⟩, q35 i⟩) q42 q47 :); (Transfer.doneBase q34.stage _ q48 :) :); (Transfer.discharge _ _ (Ray I) _ _ q33 q49 :) :);
         (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q20 (@Transfer.Prog.models_empty _) q21)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q17.stage Type ℕ) q52 :) :); (Transfer.discharge _ _ (Play I D) _ _ q16 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q55 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :)
       exact Transfer.doneClose _ _ q59))

namespace Rig
variable (r : Rig I D c X Z)

def block (a : Play I D) := r.shift (ifst a) (icomp (isnd a) r.y)

theorem legal_block : Legal r.block := by unfold block; exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (r.legal_shift J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
                                            (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                            (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D) ((I ⟶ᵢ fixed ℝ) ⟶ᵢ fixed ℤ)) J) ‹Plot x›))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.2) (fun ρ => ρ.1.2 ∘ ρ.2) (Transfer.Prog.plot_push
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (legal_auto (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty r.B) (I ⟶ᵢ fixed ℝ)) (fixed ℤ)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty D) ((I ⟶ᵢ fixed ℝ) ⟶ᵢ fixed ℤ)) J) ‹Plot x›))) (legal_auto r.y J)))

theorem block_add (a) {p q t : IPred r.B}
    (e : ∀ b, b ∈ t ↔ b ∈ p ∨ b ∈ q) (d : ∀ b, b ∈ p → b ∈ q → False) :
    r.block a t = r.block a p + r.block a q :=
  r.plus _ _ e d

theorem block_empty (a) : r.block a emptyP = 0 := by
  have h := r.block_add a (p:=emptyP) (q:=emptyP) (t:=emptyP) (by simp) (by simp)
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- Part on controls grouped by reading (used with natural delay). -/
def voice (a : Play I D) (w : r.B ⟶ᵢ J) (i : J) := r.block a (fiber w i)

theorem legal_voice : Legal (r.voice (J:=J)) := by unfold voice; exact fun I_1 => plot_fun fun J_1 r_1 x a => plot_fun fun J_2 r_2 x_1 a => plot_fun fun J_3 r_3 x_2 a => Plot.app (Plot.app (legal_block r J_3) (Plot.app
                                                     (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (plot_id J_3))))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ a => ρ.1.2 a = ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.2)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty r.B) J) J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (plot_id J_3)))) ‹Plot x_2›))

def pull (w : I ⟶ᵢ J) (s : IPred J) : IPred I := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → Prop)) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) (fun ρ =>
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Prop) (fun ρ i => (delta% (delta% ρ.1).2) ((delta% ρ.2) i)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → Prop)) (fun ρ =>
  (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (Arr I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% ρ.2) → Prop) (IPred J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
  (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) s) w) (IPred I) (by
                                                     (set_option backward.isDefEq.respectTransparency false in
                                                      have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                        (GermKit.U.standard Type) _ J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
                                                        Prop) q4 (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q28 := (fun (q7 : Reidx q1)
                                                        (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage s q8) => have q26 := (fun (q10 : ShelfModel.Sample → Type) (q11 : Rep q7.stage I q10) =>
                                                        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.models_push _
                                                        (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q7.run i)) q12 (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
                                                        have q25 := (fun (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → q10 (q15.run i) → q2 (q7.run (q15.run i))) (q17 : Rep q15.stage w q16) =>
                                                        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q10 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :);
                                                        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q7.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q3 q7) q15) :);
                                                        have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred J) _ s _ (fun i => q8 (q15.run i)) q19 (Rep.reidx q9 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        ρ.1.1.2 → ρ.1.2) (Arr I J) _ w _ q16 q20 q17 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q18
                                                        (@Transfer.tr_std q15.stage Type Prop) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (@Transfer.Prog.fits q15.stage
                                                        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ i => ρ.1.2 (ρ.2 i)) (Transfer.Prog.push
                                                        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop)
                                                        (IPred J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                        (GermKit.U.standard Type) Transfer.Prog.empty I) J) s) w) (IPred I) (fun i => ⟨⟨⟨⟨PUnit.unit, q10 (q15.run i)⟩, q2 (q7.run (q15.run i))⟩, q8 (q15.run i)⟩, q16 i⟩) q21 q23 :);
                                                        (Transfer.doneBase q15.stage _ q24 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q14 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q26 :) :);
                                                        (Transfer.discharge _ _ (IPred J) _ _ q6 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q29 :)
                                                      exact Transfer.doneClose _ _ q31))

@[simp] theorem mem_pull {w : I ⟶ᵢ J} {s : IPred J} {i : I} :
    i ∈ pull w s ↔ w i ∈ s := by (suffices q0 : ∀ {I J : Type} {s : J → Prop} {w : I → J} {i : I}, (fun i => s (w i)) i ↔ s (w i) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q4 := GermKit.U.standard Type
                                     let q8 := fixed Prop
                                     have q53 := fun (q23 : ShelfModel.Stage) => have q51 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q23 J q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q24
                                       (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Prop) q26 (@Transfer.tr_std q23 Type Prop) :);
                                       have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q50 := (fun (q29 : Reidx q23) (q30 : (i : ShelfModel.Sample) → q24 (q29.run i) → Prop) (q31 : Rep q29.stage s q30) =>
                                       have q48 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q29.stage I q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q32 (@Transfer.Prog.models_empty q29.stage) q33 :);
                                       have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q24 (q29.run i)) q34 (Rep.reidx q25 q29) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :);
                                       have q47 := (fun (q37 : Reidx q29.stage) (q38 : (i : ShelfModel.Sample) → q32 (q37.run i) → q24 (q29.run (q37.run i))) (q39 : Rep q37.stage w q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type) q4 _ I _ (fun i => q32 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q33 q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q24 (q29.run
                                       (q37.run i))) q40 (Rep.reidx (Rep.reidx q25 q29) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred J) _ s _ (fun i => q30 (q37.run i)) q41 (Rep.reidx q31 q37) :);
                                       have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _ w _ q38 q42 q39 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Prop) q40
                                       (@Transfer.tr_std q37.stage Type Prop) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q46 := (@Transfer.Prog.fits q37.stage
                                       ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ i => ρ.1.2 (ρ.2 i)) (Transfer.Prog.push
                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred J)
                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) s) w) (IPred I) (fun i => ⟨⟨⟨⟨PUnit.unit, q32
                                       (q37.run i)⟩, q24 (q29.run (q37.run i))⟩, q30 (q37.run i)⟩, q38 i⟩) q43 q45 :); (Transfer.doneBase q37.stage _ q46 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q36 q47 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29.stage (Type 1) Type) q48 :) :); (Transfer.discharge _ _ (IPred J) _ _ q28 q50 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q51 :)
                                     have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q84 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) =>
                                       have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Prop) q7
                                       (@Transfer.tr_std q1 Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q83 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q5 (q11.run i) → Prop)
                                       (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                                       have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q11.run i)) q14 (Rep.reidx q6 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :);
                                       have q82 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run i)) → q5 (q11.run (q17.run i))) (q19 : Rep q17.stage w q18) => have q80 := (fun (q20 : Reidx q17.stage)
                                       (q21 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run (q20.run i)))) (q22 : Rep q20.stage i q21) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q11.run (q17.run
                                       (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q20) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q11.run
                                       (q17.run (q20.run i)))) q54 (Rep.reidx (Rep.reidx (Rep.reidx q6 q11) q17) q20) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred J) _ s _ (fun i => q12 (q17.run
                                       (q20.run i))) q55 (Rep.reidx (Rep.reidx q13 q17) q20) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _ w _ (fun i => q18 (q20.run i)) q56
                                       (@Rep.reidx _ _ _ w q18 q19 q20) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i =>
                                       Prop) q54 (@Transfer.tr_std q20.stage Type Prop) :); have q60 := (@Transfer.Prog.models_push q20.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I q8) (Transfer.Prog.push
                                       ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) q8) (pull w s) (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q17.run (q20.run i)))⟩, Prop⟩)
                                       (fun i i_1 => q12 (q17.run (q20.run i)) (q18 (q20.run i) i_1)) q59 q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q21 q60 q22 :);
                                       have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 (pull w s) i) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Prop) q8 _ (ieval (pull w s) i) _ (fun i => q12 (q17.run
                                       (q20.run i)) (q18 (q20.run i) (q21 i))) (@Transfer.Prog.models_empty q20.stage) q62 :); have q64 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _
                                       (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ w _ (fun i => q18 (q20.run i)) q55 (@Rep.reidx _ _ _ w q18 q19 q20) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q21 q65 q22 :);
                                       have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J w i) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q11.run (q17.run (q20.run i))))
                                       (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q11) q17) q20) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Prop) q68
                                       (@Transfer.tr_std q20.stage Type Prop) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J q8) _ s _ (fun i => q12 (q17.run (q20.run i))) q69 (Rep.reidx
                                       (Rep.reidx q13 q17) q20) :); have q71 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push
                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr J q8) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                       Type) q4 Transfer.Prog.empty J) q8) s) (ieval w i) (fun i => ⟨⟨⟨PUnit.unit, q5 (q11.run (q17.run (q20.run i)))⟩, Prop⟩, q12 (q17.run (q20.run i))⟩) (fun i => q18 (q20.run i) (q21 i)) q70 q67 :);
                                       have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q8 s (ieval w i)) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Prop) q8 _ (ieval s (ieval w i)) _ (fun i => q12 (q17.run
                                       (q20.run i)) (q18 (q20.run i) (q21 i))) (@Transfer.Prog.models_empty q20.stage) q72 :); have q74 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q73 :); have q75 := (Transfer.tr_iff (i ∈ pull w s)
                                       (ieval w i ∈ s) _ _ q64 q74 :); have q78 := (fun (q76 : ShelfModel.Sample) => @q0 (q2 (q11.run (q17.run (q20.run q76)))) (q5 (q11.run (q17.run (q20.run q76)))) (q12 (q17.run (q20.run q76))) (q18
                                       (q20.run q76)) (q21 q76) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q75 q78) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q11) q17) q80 :) :); (Transfer.discharge _ _
                                       (Arr I J) _ _ q16 q82 :) :); (Transfer.discharge _ _ (IPred J) _ _ q10 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q84 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q86 :)
                                     exact Transfer.doneClose _ _ q88); clear I J mem_pull w s i; intro I J s w i); rfl

theorem sum_voice [G.Small J] (a : Play I D) (w : r.B ⟶ᵢ J) :
    (∑ₕ i, r.voice a w i) = r.eval a := by
  have h := Hom.sum_of_steps (hu := by exact fun I_1 => plot_fun fun J_1 r_1 x a_1 => Plot.app (Plot.app (legal_block r J_1) (legal_auto a J_1)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ i => ρ.1.2 (ρ.2 i)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ =>
    ρ.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty r.B) J) J_1) ‹Plot x›) (legal_auto w J_1))))
    (hf := by exact fun I_1 => Plot.app (Plot.app (legal_voice r I_1) (legal_auto a I_1)) (legal_auto w I_1)) (fun s => r.block a (pull w s)) (r.voice a w)
    (fun s i hi => r.block_add a (p:=fiber w i) (by simp) (by simp; grind))
  rw [show pull w fullP = fullP by (suffices q0 : ∀ (capture : Type) {J : Type} (w : capture → J), (fun i => (fun x => True) (w i)) = fun x => True from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       let q4 := GermKit.U.standard Type
                                       let q13 := Arr r.B J
                                       let q37 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty r.B) J
                                       have q45 := fun (q14 : ShelfModel.Stage) => have q43 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q14 J q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q15
                                         (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q14 Type Prop) :);
                                         have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q42 := (fun (q20 : Reidx q14) (q21 : (i : ShelfModel.Sample) → q15 (q20.run i) → Prop) (q22 : Rep q20.stage
                                         (I := IPred J) (α := fun (i : ShelfModel.Sample) => q15 (q20.run i) → Prop) fullP q21) => have q40 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q20.stage r.B q23) =>
                                         have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ q23 (@Transfer.Prog.models_empty q20.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q15
                                         (q20.run i)) q25 (Rep.reidx q16 q20) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q39 := (fun (q28 : Reidx q20.stage) (q29 : (i : ShelfModel.Sample) → q23
                                         (q28.run i) → q15 (q20.run (q28.run i))) (q30 : Rep q28.stage w q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ (fun i => q23 (q28.run i))
                                         (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q24 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q15 (q20.run (q28.run i))) q31 (Rep.reidx
                                         (Rep.reidx q16 q20) q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred J) _ fullP _ (fun i => q21 (q28.run i)) q32 (Rep.reidx q22 q28) :);
                                         have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q13 _ w _ q29 q33 q30 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q31
                                         (@Transfer.tr_std q28.stage Type Prop) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q38 := (@Transfer.Prog.fits q28.stage
                                         ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ i => ρ.1.2 (ρ.2 i)) (Transfer.Prog.push
                                         ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.1.2 → ρ.1.2) q13 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred J) q37 fullP) w)
                                         (IPred r.B) (fun i => ⟨⟨⟨⟨PUnit.unit, q23 (q28.run i)⟩, q15 (q20.run (q28.run i))⟩, q21 (q28.run i)⟩, q29 i⟩) q34 q36 :); (Transfer.doneBase q28.stage _ q38 :) :);
                                         (Transfer.discharge _ _ q13 _ _ q27 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20.stage (Type 1) Type) q40 :) :); (Transfer.discharge _ _ (IPred J) _ _ q19 q42 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 1) Type) q43 :)
                                       have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 r.B q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q60 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5 q7 q6 :);
                                         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q59 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → q5 (q10.run i))
                                         (q12 : Rep q10.stage w q11) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :);
                                         have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@fullP._proof_1 J) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ (fun i => q2 (q10.run i))
                                         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run i)) q48 (Rep.reidx q6 q10) :);
                                         have q50 := (@Transfer.Prog.models_push q10.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred J) q37 fullP (fun i => ⟨⟨PUnit.unit, q2 (q10.run i)⟩, q5 (q10.run i)⟩) (fun i x =>
                                         True) q49 q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q13 _ w _ q11 q50 q12 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q51 :);
                                         have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@fullP._proof_1 r.B) _ q48 :); have q54 := (Transfer.tr_eq _ _ (pull w fullP) fullP _ _ q52 q53 :); have q57 := (fun (q55 : ShelfModel.Sample) => @q0
                                         (q2 (q10.run q55)) (q5 (q10.run q55)) (q11 q55) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q54 q57) :) :); (Transfer.discharge _ _ q13 _ _ q9 q59 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :)
                                       exact Transfer.doneClose _ _ q64); rename_i qc0; clear J sum_voice qc0 w h; intro capture J w); rfl,
      show pull w emptyP = emptyP by (suffices q0 : ∀ (capture : Type) {J : Type} (w : capture → J), (fun i => (fun x => False) (w i)) = fun x => False from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q4 := GermKit.U.standard Type
                                         let q13 := Arr r.B J
                                         let q37 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty r.B) J
                                         have q45 := fun (q14 : ShelfModel.Stage) => have q43 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q14 J q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q15
                                           (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q14 Type Prop) :);
                                           have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q42 := (fun (q20 : Reidx q14) (q21 : (i : ShelfModel.Sample) → q15 (q20.run i) → Prop) (q22 : Rep q20.stage
                                           (I := IPred J) (α := fun (i : ShelfModel.Sample) => q15 (q20.run i) → Prop) emptyP q21) => have q40 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q20.stage r.B q23) =>
                                           have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ q23 (@Transfer.Prog.models_empty q20.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i =>
                                           q15 (q20.run i)) q25 (Rep.reidx q16 q20) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q39 := (fun (q28 : Reidx q20.stage)
                                           (q29 : (i : ShelfModel.Sample) → q23 (q28.run i) → q15 (q20.run (q28.run i))) (q30 : Rep q28.stage w q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ (fun i => q23
                                           (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q24 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q15 (q20.run (q28.run i))) q31 (Rep.reidx
                                           (Rep.reidx q16 q20) q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred J) _ emptyP _ (fun i => q21 (q28.run i)) q32 (Rep.reidx q22 q28) :);
                                           have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q13 _ w _ q29 q33 q30 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q31
                                           (@Transfer.tr_std q28.stage Type Prop) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q38 := (@Transfer.Prog.fits q28.stage
                                           ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ i => ρ.1.2 (ρ.2 i)) (Transfer.Prog.push
                                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.1.2 → ρ.1.2) q13 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred J) q37 emptyP) w)
                                           (IPred r.B) (fun i => ⟨⟨⟨⟨PUnit.unit, q23 (q28.run i)⟩, q15 (q20.run (q28.run i))⟩, q21 (q28.run i)⟩, q29 i⟩) q34 q36 :); (Transfer.doneBase q28.stage _ q38 :) :);
                                           (Transfer.discharge _ _ q13 _ _ q27 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20.stage (Type 1) Type) q40 :) :); (Transfer.discharge _ _ (IPred J) _ _ q19 q42 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 1) Type) q43 :)
                                         have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 r.B q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q60 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5 q7 q6 :);
                                           have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q59 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → q5 (q10.run i))
                                           (q12 : Rep q10.stage w q11) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :);
                                           have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@emptyP._proof_1 J) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ (fun i => q2 (q10.run i))
                                           (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run i)) q48 (Rep.reidx q6 q10) :);
                                           have q50 := (@Transfer.Prog.models_push q10.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred J) q37 emptyP (fun i => ⟨⟨PUnit.unit, q2 (q10.run i)⟩, q5 (q10.run i)⟩)
                                           (fun i x => False) q49 q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q13 _ w _ q11 q50 q12 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (Transfer.doneClose _ _ q45) _ q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@emptyP._proof_1 r.B) _ q48 :); have q54 := (Transfer.tr_eq _ _ (pull w emptyP) emptyP _ _ q52 q53 :);
                                           have q57 := (fun (q55 : ShelfModel.Sample) => @q0 (q2 (q10.run q55)) (q5 (q10.run q55)) (q11 q55) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q54 q57) :) :);
                                           (Transfer.discharge _ _ q13 _ _ q9 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :)
                                         exact Transfer.doneClose _ _ q64); rename_i qc0; clear J sum_voice qc0 w h; intro capture J w); rfl, block_empty,add_zero] at h
  exact h.symm

set_option maxHeartbeats 4000000 in
theorem reverb_eval [G.Small J] (a : Play I D) (w : Ray I) (n : r.B ⟶ᵢ J)
    (d : J → ℕˢ) (eq : ∀ b, d (n b) = isnd w (r.y b)) (z : c.Time) :
    r.eval (reverb a w z) = tuned c r.v d (r.voice a n) z := by
  rw [←r.sum_voice _ n]
  apply Hom.sum_congr; intro i
  rw [voice,voice,block,block,
    show ifst (reverb a w z) = ifst a by (suffices q0 : ∀ {D I : Type} (a : D × ((I → ℝ) → ℤ)) (capture : ℕ) (z : Fin capture) (w : ((I → ℝ) → ℕ) × ((I → ℝ) → ℕ)), (a.1, fun y => a.2 y + Nat.cast z.val * Nat.cast (w.2 y)).1 = a.1 from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q4 := GermKit.U.standard Type
                                             let q8 := Arr I (fixed ℝ)
                                             let q15 := Arr q8 (fixed ℤ)
                                             have q104 := fun (q46 : ShelfModel.Stage) => have q102 := (fun (q47 : ShelfModel.Sample → Type) (q48 : Rep q46 D q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q47
                                               (@Transfer.Prog.models_empty q46) q48 :); have q100 := (fun (q49 : ShelfModel.Sample → Type) (q50 : Rep q46 I q49) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q49
                                               (@Transfer.Prog.models_empty q46) q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q52 (@Transfer.tr_std q46 Type ℝ) :);
                                               have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q49 i → ℝ)
                                               (@Transfer.Prog.models_empty q46) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q55 (@Transfer.tr_std q46 Type ℤ) :);
                                               have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => (q49 i → ℝ) → ℤ) q51 q57 :);
                                               have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q99 := (fun (q60 : Reidx q46) (q61 : (i : ShelfModel.Sample) → q47 (q60.run i) × ((q49 (q60.run i) → ℝ) → ℤ))
                                               (q62 : Rep q60.stage a q61) => have q97 := (fun (q63 : ShelfModel.Sample → ℕ) (q64 : Rep q60.stage (Clock.N c) q63) => have q95 := (fun (q65 : Reidx q60.stage)
                                               (q66 : (i : ShelfModel.Sample) → Fin (q63 (q65.run i))) (q67 : Rep q65.stage z q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q49 (q60.run (q65.run i)))
                                               (@Transfer.Prog.models_empty q65.stage) (Rep.reidx (Rep.reidx q50 q60) q65) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q68
                                               (@Transfer.tr_std q65.stage Type ℝ) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _
                                               (fun i => q49 (q60.run (q65.run i)) → ℝ) (@Transfer.Prog.models_empty q65.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q71
                                               (@Transfer.tr_std q65.stage Type ℕ) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _
                                               (fun i => (q49 (q60.run (q65.run i)) → ℝ) → ℕ) (@Transfer.Prog.models_empty q65.stage) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q49 (q60.run
                                               (q65.run i)) → ℝ) → ℕ) q74 q73 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :); have q94 := (fun (q77 : Reidx q65.stage) (q78 : (i : ShelfModel.Sample) → ((q49
                                               (q60.run (q65.run (q77.run i))) → ℝ) → ℕ) × ((q49 (q60.run (q65.run (q77.run i))) → ℝ) → ℕ)) (q79 : Rep q77.stage w q78) => have q80 := (Rep.reidx (Rep.reidx (Rep.reidx q48 q60) q65) q77 :);
                                               have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q47 (q60.run (q65.run (q77.run i)))) (@Transfer.Prog.models_empty q77.stage) q80 :); have q82 := (Rep.reidx
                                               (Rep.reidx (Rep.reidx q50 q60) q65) q77 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q49 (q60.run (q65.run (q77.run i)))) q81 q82 :);
                                               have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Play I D) _ a _ (fun i => q61 (q65.run (q77.run i))) q83 (@Rep.reidx _ _ _ a _
                                               (@Rep.reidx _ _ _ a q61 q62 q65) q77) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q63 (q65.run (q77.run i))) q84 (Rep.reidx
                                               (Rep.reidx q64 q65) q77) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Clock.Time c) _ z _ (fun i => q66 (q77.run i)) q85 (Rep.reidx q67 q77) :);
                                               have q87 := (Transfer.Prog.models_push _ (fun ρ => ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Ray I) _ w _ q78 q86 q79 :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Type) q4 _ q8 _ (fun i => q49 (q60.run (q65.run (q77.run i))) → ℝ) (@Transfer.Prog.models_empty q77.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q77.stage) q82) (@Transfer.tr_std _ Type ℝ))) :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q88 (@Transfer.tr_std q77.stage Type ℤ) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :);
                                               have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => (q49 (q60.run (q65.run (q77.run i))) → ℝ) → ℤ) q81 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                               ρ.1.2 × ρ.2) _ _ q91 :); have q93 := (@Transfer.Prog.fits q77.stage
                                               ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) × ℕ) × Fin ρ.2) × ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (fun ρ =>
                                               ρ.1.1.1.1.1.2 × ((ρ.1.1.1.1.2 → ℝ) → ℤ)) (fun ρ => (ρ.1.1.1.2.1, fun y => ρ.1.1.1.2.2 y + Nat.cast ρ.1.2.val * Nat.cast (ρ.2.2 y))) (Transfer.Prog.push
                                               ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) × ℕ) × Fin ρ.2) (fun ρ => ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Ray I) (Transfer.Prog.push
                                               ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) × ℕ) (fun ρ => Fin ρ.2) (Clock.Time c) (Transfer.Prog.push
                                               ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ((ρ.2 → ℝ) → ℤ))
                                               (Play I D) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) I) a) (Clock.N c)) z) w) (Play I D) (fun i =>
                                               ⟨⟨⟨⟨⟨⟨PUnit.unit, q47 (q60.run (q65.run (q77.run i)))⟩, q49 (q60.run (q65.run (q77.run i)))⟩, q61 (q65.run (q77.run i))⟩, q63 (q65.run (q77.run i))⟩, q66 (q77.run i)⟩, q78 i⟩) q87 q92 :);
                                               (Transfer.doneBase q77.stage _ q93 :) :); (Transfer.discharge _ _ (Ray I) _ _ q76 q94 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q63 (@Transfer.Prog.models_empty _) q64)) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60.stage Type ℕ) q97 :) :);
                                               (Transfer.discharge _ _ (Play I D) _ _ q59 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 1) Type) q100 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 1) Type) q102 :)
                                             have q130 := fun (q1 : ShelfModel.Stage) => have q128 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q126 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5
                                               (@Transfer.Prog.models_empty q1) q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q9 (@Transfer.tr_std q1 Type ℝ) :);
                                               have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q5 i → ℝ)
                                               (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q12 (@Transfer.tr_std q1 Type ℤ) :);
                                               have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => (q5 i → ℝ) → ℤ) q7 q14 :);
                                               have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q125 := (fun (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → q2 (q18.run i) × ((q5 (q18.run i) → ℝ) → ℤ))
                                               (q20 : Rep q18.stage a q19) => have q123 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q18.stage (Clock.N c) q21) => have q121 := (fun (q23 : Reidx q18.stage)
                                               (q24 : (i : ShelfModel.Sample) → Fin (q21 (q23.run i))) (q25 : Rep q23.stage z q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q18.run (q23.run i)))
                                               (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q6 q18) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q26
                                               (@Transfer.tr_std q23.stage Type ℝ) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _
                                               (fun i => q5 (q18.run (q23.run i)) → ℝ) (@Transfer.Prog.models_empty q23.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q29
                                               (@Transfer.tr_std q23.stage Type ℕ) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _
                                               (fun i => (q5 (q18.run (q23.run i)) → ℝ) → ℕ) (@Transfer.Prog.models_empty q23.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q5 (q18.run
                                               (q23.run i)) → ℝ) → ℕ) q32 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q120 := (fun (q35 : Reidx q23.stage) (q36 : (i : ShelfModel.Sample) → ((q5
                                               (q18.run (q23.run (q35.run i))) → ℝ) → ℕ) × ((q5 (q18.run (q23.run (q35.run i))) → ℝ) → ℕ)) (q37 : Rep q35.stage w q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _
                                               (fun i => q2 (q18.run (q23.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q18) q23) q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Type) q4 _ I _ (fun i => q5 (q18.run (q23.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q18) q23) q35) :);
                                               have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q39 (@Transfer.tr_std q35.stage Type ℝ) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                               ρ.1.2 → ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q5 (q18.run (q23.run (q35.run i))) → ℝ) (@Transfer.Prog.models_empty q35.stage) q41 :);
                                               have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q42 (@Transfer.tr_std q35.stage Type ℤ) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                               ρ.1.2 → ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => (q5 (q18.run (q23.run (q35.run i))) → ℝ) → ℤ) q38 q44 :);
                                               have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q18.run (q23.run (q35.run i)))) q38 (Rep.reidx (Rep.reidx (Rep.reidx q6 q18) q23) q35) :);
                                               have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Play I D) _ a _ (fun i => q19 (q23.run (q35.run i))) q105 (Rep.reidx (@Rep.reidx _ _ _ a q19 q20 q23) q35) :);
                                               have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q21 (q23.run (q35.run i))) q106 (Rep.reidx (Rep.reidx q22 q23) q35) :);
                                               have q108 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Clock.Time c) _ z _ (fun i => q24 (q35.run i)) q107 (Rep.reidx q25 q35) :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
                                               ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Ray I) _ w _ q36 q108 q37 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q104) _ q109 :);
                                               have q111 := (@Transfer.Prog.models_push q35.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj D q15) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) q15) (reverb a w z) (fun i => ⟨⟨PUnit.unit, q2 (q18.run (q23.run (q35.run i)))⟩, (q5 (q18.run (q23.run
                                               (q35.run i))) → ℝ) → ℤ⟩) (fun i => ((q19 (q23.run (q35.run i))).1, fun y => (q19 (q23.run (q35.run i))).2 y + Nat.cast (q24 (q35.run i)).val * Nat.cast ((q36 i).2 y))) q45 q110 :);
                                               have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 D q15 (reverb a w z)) _ q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 D q15 a) _
                                               (@Transfer.Prog.models_push _ _ _ _ _ a _ _ q45 (Rep.reidx (@Rep.reidx _ _ _ a q19 q20 q23) q35)) :); have q114 := (Transfer.tr_eq _ _ (ifst (reverb a w z)) (ifst a) _ _ q112 q113 :);
                                               have q118 : (∀ (q115 : ShelfModel.Sample), ((q19 (q23.run (q35.run q115))).1, fun y => (q19 (q23.run (q35.run q115))).2 y + Nat.cast (q24 (q35.run q115)).val * Nat.cast
                                                 ((q36 q115).2 y)).1 = (q19 (q23.run (q35.run q115))).1) := (fun (q115 : ShelfModel.Sample) => let q116 := (q23.run (q35.run q115) :); (@q0 (q2 (q18.run q116)) (q5 (q18.run q116)) (q19 q116)
                                               (q21 q116) (q24 (q35.run q115)) (q36 q115) :) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q114 q118) :) :); (Transfer.discharge _ _ (Ray I) _ _ q34 q120 :) :);
                                               (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q21 (@Transfer.Prog.models_empty _) q22)) q121 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℕ) q123 :) :); (Transfer.discharge _ _ (Play I D) _ _ q17 q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                               (Type 1) Type) q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q128 :)
                                             exact Transfer.doneClose _ _ q130); clear I D r reverb_eval a w n eq z; intro D I a capture z w); rfl]
  apply r.phase
  intro b h
  rw [←mem_fiber.mp h,eq]
  (suffices q0 : ∀ (capture : Type) {I D : Type} (a : D × ((I → ℝ) → ℤ)) (capture_1 : ℕ) (z : Fin capture_1) (w : ((I → ℝ) → ℕ) × ((I → ℝ) → ℕ)) (capture_2 : capture → I → ℝ) (b : capture), ((a.1, fun y => a.2 y + Nat.cast z.val * Nat.cast
     (w.2 y)).2 ∘ capture_2) b = (a.2 ∘ capture_2) b + Nat.cast z.val * Nat.cast (w.2 (capture_2 b)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q10 := Arr I (fixed ℝ)
      let q17 := Arr q10 (fixed ℤ)
      let q53 := reverb a w z
      let q54 := icomp (isnd q53) r.y
      have q125 := fun (q67 : ShelfModel.Stage) => have q123 := (fun (q68 : ShelfModel.Sample → Type) (q69 : Rep q67 D q68) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q68 (@Transfer.Prog.models_empty q67) q69 :);
        have q121 := (fun (q70 : ShelfModel.Sample → Type) (q71 : Rep q67 I q70) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q70 (@Transfer.Prog.models_empty q67) q71 :); have q74 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q73 (@Transfer.tr_std q67 Type ℝ) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _
        (fun i => q70 i → ℝ) (@Transfer.Prog.models_empty q67) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q76 (@Transfer.tr_std q67 Type ℤ) :); have q78 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => (q70 i → ℝ) → ℤ) q72 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q79 :);
        have q120 := (fun (q81 : Reidx q67) (q82 : (i : ShelfModel.Sample) → q68 (q81.run i) × ((q70 (q81.run i) → ℝ) → ℤ)) (q83 : Rep q81.stage a q82) => have q118 := (fun (q84 : ShelfModel.Sample → ℕ) (q85 : Rep q81.stage
        (Clock.N c) q84) => have q116 := (fun (q86 : Reidx q81.stage) (q87 : (i : ShelfModel.Sample) → Fin (q84 (q86.run i))) (q88 : Rep q86.stage z q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q70
        (q81.run (q86.run i))) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx (Rep.reidx q71 q81) q86) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q89
        (@Transfer.tr_std q86.stage Type ℝ) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q70 (q81.run (q86.run i)) → ℝ)
        (@Transfer.Prog.models_empty q86.stage) q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q92 (@Transfer.tr_std q86.stage Type ℕ) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q70 (q81.run (q86.run i)) → ℝ) → ℕ) (@Transfer.Prog.models_empty q86.stage) q94 :);
        have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q70 (q81.run (q86.run i)) → ℝ) → ℕ) q95 q94 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q96 :); have q115 := (fun
        (q98 : Reidx q86.stage) (q99 : (i : ShelfModel.Sample) → ((q70 (q81.run (q86.run (q98.run i))) → ℝ) → ℕ) × ((q70 (q81.run (q86.run (q98.run i))) → ℝ) → ℕ)) (q100 : Rep q98.stage w q99) => have q101 := (Rep.reidx (Rep.reidx
        (Rep.reidx q69 q81) q86) q98 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q68 (q81.run (q86.run (q98.run i)))) (@Transfer.Prog.models_empty q98.stage) q101 :); have q103 := (Rep.reidx (Rep.reidx
        (Rep.reidx q71 q81) q86) q98 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q70 (q81.run (q86.run (q98.run i)))) q102 q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Play I D) _ a _ (fun i => q82 (q86.run (q98.run i))) q104 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q82 q83 q86) q98) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _
        (fun i => q84 (q86.run (q98.run i))) q105 (Rep.reidx (Rep.reidx q85 q86) q98) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Clock.Time c) _ z _ (fun i => q87 (q98.run i)) q106 (Rep.reidx q88 q98) :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Ray I) _ w _ q99 q107 q100 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q70 (q81.run (q86.run
        (q98.run i))) → ℝ) (@Transfer.Prog.models_empty q98.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
        (@Transfer.Prog.models_empty q98.stage) q103) (@Transfer.tr_std _ Type ℝ))) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q109 (@Transfer.tr_std q98.stage Type ℤ) :);
        have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => (q70 (q81.run (q86.run (q98.run i))) → ℝ) → ℤ) q102 q111 :);
        have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q112 :); have q114 := (@Transfer.Prog.fits q98.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) × ℕ) × Fin ρ.2) × ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (fun ρ => ρ.1.1.1.1.1.2 × ((ρ.1.1.1.1.2 → ℝ) → ℤ)) (fun ρ =>
        (ρ.1.1.1.2.1, fun y => ρ.1.1.1.2.2 y + Nat.cast ρ.1.2.val * Nat.cast (ρ.2.2 y))) (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) × ℕ) × Fin ρ.2) (fun ρ =>
        ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Ray I) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) × ℕ) (fun ρ => Fin ρ.2) (Clock.Time c) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Play I D) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) I) a) (Clock.N c)) z) w) (Play I D) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q68 (q81.run (q86.run (q98.run i)))⟩, q70 (q81.run
        (q86.run (q98.run i)))⟩, q82 (q86.run (q98.run i))⟩, q84 (q86.run (q98.run i))⟩, q87 (q98.run i)⟩, q99 i⟩) q108 q113 :); (Transfer.doneBase q98.stage _ q114 :) :); (Transfer.discharge _ _ (Ray I) _ _ q97 q115 :) :);
        (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q84 (@Transfer.Prog.models_empty _) q85)) q116 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q81.stage Type ℕ) q118 :) :); (Transfer.discharge _ _ (Play I D) _ _ q80 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 1) Type) q121 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 1) Type) q123 :)
      let q143 := icomp (isnd a) r.y
      let q144 := ieval (isnd w) (ieval r.y b)
      let q145 : (Hy ℤ) := hnatCast q144
      let q146 := zval z * q145
      have q147 := @instAddHy._proof_1 ℤ Int.instAdd (ieval q143 b) q146
      have q163 := @ieval._proof_1 (Page I) (fixed ℕ) (isnd w) (ieval r.y b)
      have q202 := fun (q1 : ShelfModel.Stage) => have q200 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 r.B q2) => have q198 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q11 (@Transfer.tr_std q1 Type ℝ) :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q5 i → ℝ) (@Transfer.Prog.models_empty q1) q13 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q14 (@Transfer.tr_std q1 Type ℤ) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q196 := (fun
        (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 D q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _
        (fun i => (q5 i → ℝ) → ℤ) q9 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q195 := (fun (q20 : Reidx q1) (q21 : (i : ShelfModel.Sample) → q7 (q20.run i) × ((q5 (q20.run i) → ℝ) → ℤ))
        (q22 : Rep q20.stage a q21) => have q193 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q20.stage (Clock.N c) q23) => have q191 := (fun (q25 : Reidx q20.stage) (q26 : (i : ShelfModel.Sample) → Fin (q23 (q25.run i)))
        (q27 : Rep q25.stage z q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q20.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q6 q20) q25) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q28 (@Transfer.tr_std q25.stage Type ℝ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q5 (q20.run (q25.run i)) → ℝ) (@Transfer.Prog.models_empty q25.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed ℕ) _ (fun i => ℕ) q31 (@Transfer.tr_std q25.stage Type ℕ) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i =>
        (q5 (q20.run (q25.run i)) → ℝ) → ℕ) (@Transfer.Prog.models_empty q25.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q5 (q20.run (q25.run i)) → ℝ) → ℕ) q34 q33 :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q190 := (fun (q37 : Reidx q25.stage) (q38 : (i : ShelfModel.Sample) → ((q5 (q20.run (q25.run (q37.run i))) → ℝ) → ℕ) × ((q5 (q20.run (q25.run
        (q37.run i))) → ℝ) → ℕ)) (q39 : Rep q37.stage w q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ (fun i => q2 (q20.run (q25.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q20) q25) q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q20.run (q25.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q20) q25) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q41 (@Transfer.tr_std q37.stage Type ℝ) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q5 (q20.run (q25.run (q37.run i))) → ℝ) q40 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :);
        have q188 := (fun (q46 : Reidx q37.stage) (q47 : (i : ShelfModel.Sample) → q2 (q20.run (q25.run (q37.run (q46.run i)))) → q5 (q20.run (q25.run (q37.run (q46.run i)))) → ℝ) (q48 : Rep q46.stage r.y q47) => have q49 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q20) q25) q37) q46 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q20) q25) q37) q46 :); have q129 := (Rep.reidx (Rep.reidx (Rep.reidx q24 q25) q37) q46 :); have q187 := (fun
        (q50 : Reidx q46.stage) (q51 : (i : ShelfModel.Sample) → q2 (q20.run (q25.run (q37.run (q46.run (q50.run i)))))) (q52 : Rep q50.stage b q51) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q20.run
        (q25.run (q37.run (q46.run (q50.run i)))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q20) q25) q37) q46) q50) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q55 (@Transfer.tr_std q50.stage Type ℝ) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ (fun i => q2 (q20.run (q25.run (q37.run (q46.run (q50.run i)))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q4 _ r.B _ q49 q50) :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q5 (q20.run (q25.run (q37.run (q46.run (q50.run i))))) → ℝ) q58 q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _
        (fun i => ℤ) q59 (@Transfer.tr_std q50.stage Type ℤ) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q7 (q20.run (q25.run (q37.run (q46.run (q50.run i)))))) (@Transfer.Prog.models_empty q50.stage)
        (Rep.reidx q61 q50) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q5 (q20.run (q25.run (q37.run (q46.run (q50.run i))))) → ℝ) (@Transfer.Prog.models_empty q50.stage) q57 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q63 (@Transfer.tr_std q50.stage Type ℤ) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => (q5 (q20.run (q25.run (q37.run (q46.run (q50.run i))))) → ℝ) → ℤ) q62 q65 :); have q126 := (Rep.reidx (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _
        (@Rep.reidx _ _ _ a q21 q22 q25) q37) q46) q50 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q20.run (q25.run (q37.run (q46.run (q50.run i)))))) q62 (@Rep.reidx _ q4 _ I _
        (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q20) q25) q37) q46) q50) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Play I D) _ a _ (fun i => q21 (q25.run (q37.run (q46.run
        (q50.run i))))) q127 q126 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q23 (q25.run (q37.run (q46.run (q50.run i))))) q128 (Rep.reidx q129 q50) :);
        have q131 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Clock.Time c) _ z _ (fun i => q26 (q37.run (q46.run (q50.run i)))) q130 (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q26 q27 q37) q46) q50) :);
        have q132 := (Transfer.Prog.models_push _ (fun ρ => ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Ray I) _ w _ (fun i => q38 (q46.run (q50.run i))) q131 (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w q38 q39 q46) q50) :);
        have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q125) _ q132 :); have q134 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj D q17)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) q17) q53 (fun i => ⟨⟨PUnit.unit, q7 (q20.run (q25.run (q37.run (q46.run (q50.run i)))))⟩, (q5
        (q20.run (q25.run (q37.run (q46.run (q50.run i))))) → ℝ) → ℤ⟩) (fun i => ((q21 (q25.run (q37.run (q46.run (q50.run i))))).1, fun y => (q21 (q25.run (q37.run (q46.run (q50.run i))))).2 y + Nat.cast (q26 (q37.run (q46.run
        (q50.run i)))).val * Nat.cast ((q38 (q46.run (q50.run i))).2 y))) q66 q133 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 D q17 q53) _ q134 :); have q136 := (@Transfer.Prog.models_push q50.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty r.B) q10) (fixed ℤ)) (isnd q53) (fun i => ⟨⟨⟨PUnit.unit, q2 (q20.run (q25.run (q37.run (q46.run (q50.run i)))))⟩, q5 (q20.run (q25.run (q37.run (q46.run
        (q50.run i))))) → ℝ⟩, ℤ⟩) (fun i => ((q21 (q25.run (q37.run (q46.run (q50.run i))))).1, fun y => (q21 (q25.run (q37.run (q46.run (q50.run i))))).2 y + Nat.cast (q26 (q37.run (q46.run (q50.run i)))).val * Nat.cast ((q38 (q46.run
        (q50.run i))).2 y)).2) q60 q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr r.B q10) _ r.y _ (fun i => q47 (q50.run i)) q136 (@Rep.reidx _ _ _ r.y q47 q48 q50) :);
        have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 r.B q10 (fixed ℤ) (isnd q53) r.y) _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q58
        (@Transfer.tr_std q50.stage Type ℤ) :); have q140 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr r.B (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty r.B) (fixed ℤ)) q54 (fun i => ⟨⟨PUnit.unit, q2 (q20.run (q25.run (q37.run (q46.run (q50.run i)))))⟩, ℤ⟩) (fun i => ((q21 (q25.run (q37.run (q46.run
        (q50.run i))))).1, fun y => (q21 (q25.run (q37.run (q46.run (q50.run i))))).2 y + Nat.cast (q26 (q37.run (q46.run (q50.run i)))).val * Nat.cast ((q38 (q46.run (q50.run i))).2 y)).2 ∘ q47 (q50.run i)) q139 q138 :);
        have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) r.B _ b _ q51 q140 q52 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 r.B (fixed ℤ) q54 b) _ q141 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _
        (@isnd._proof_1 D q17 a) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ _ q66 q126) :); have q149 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q17
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty r.B) q10) (fixed ℤ))
        (isnd a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q20.run (q25.run (q37.run (q46.run (q50.run i)))))⟩, q5 (q20.run (q25.run (q37.run (q46.run (q50.run i))))) → ℝ⟩, ℤ⟩) (fun i => (q21 (q25.run (q37.run (q46.run (q50.run i))))).2) q60 q148 :);
        have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr r.B q10) _ r.y _ (fun i => q47 (q50.run i)) q149 (@Rep.reidx _ _ _ r.y q47 q48 q50) :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _
        (@icomp._proof_1 r.B q10 (fixed ℤ) (isnd a) r.y) _ q150 :); have q152 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr r.B (fixed ℤ)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty r.B) (fixed ℤ)) q143 (fun i => ⟨⟨PUnit.unit, q2 (q20.run (q25.run (q37.run (q46.run (q50.run i)))))⟩, ℤ⟩) (fun i =>
        (q21 (q25.run (q37.run (q46.run (q50.run i))))).2 ∘ q47 (q50.run i)) q139 q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) r.B _ b _ q51 q152 q52 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 r.B (fixed ℤ) q143 b) _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval q143 b) _ (fun i => ((q21 (q25.run (q37.run (q46.run (q50.run i))))).2 ∘ q47 (q50.run i)) (q51 i))
        (@Transfer.Prog.models_empty q50.stage) q154 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q23 (q25.run (q37.run (q46.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage)
        (Rep.reidx q129 q50) :); have q157 := (Rep.reidx (Rep.reidx (Rep.reidx q27 q37) q46) q50 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.N c)) _ z _ (fun i => q26 (q37.run (q46.run
        (q50.run i)))) q156 q157 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) z) _ q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval z) _ (fun i => (q26 (q37.run (q46.run
        (q50.run i)))).val) (@Transfer.Prog.models_empty q50.stage) q159 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval z)) _ q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ (zval z) _ (fun i => Nat.cast (q26 (q37.run (q46.run (q50.run i)))).val) (@Transfer.Prog.models_empty q50.stage) q161 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q5 (q20.run
        (q25.run (q37.run (q46.run (q50.run i))))) → ℝ) → ℕ) (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q50.stage) q57) (@Transfer.tr_std _ Type ℕ))) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q5 (q20.run (q25.run (q37.run (q46.run
        (q50.run i))))) → ℝ) → ℕ) q164 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q50.stage) q57)
        (@Transfer.tr_std _ Type ℕ))) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj (Meter I) (Meter I)) _ w _ (fun i => q38 (q46.run (q50.run i))) q165 (@Rep.reidx _ _ _ w _
        (@Rep.reidx _ _ _ w q38 q39 q46) q50) :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (Meter I) (Meter I) w) _ q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q5
        (q20.run (q25.run (q37.run (q46.run (q50.run i))))) → ℝ) (@Transfer.Prog.models_empty q50.stage) q57 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q168
        (@Transfer.tr_std q50.stage Type ℕ) :); have q170 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Page I) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I)) (fixed ℕ)) (isnd w) (fun i => ⟨⟨PUnit.unit, q5 (q20.run (q25.run (q37.run (q46.run (q50.run i))))) → ℝ⟩, ℕ⟩) (fun i => (q38 (q46.run
        (q50.run i))).2) q169 q167 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr r.B q10) _ r.y _ (fun i => q47 (q50.run i)) q59 (@Rep.reidx _ _ _ r.y q47 q48 q50) :); have q172 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) r.B _ b _ q51 q171 q52 :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 r.B q10 r.y b) _ q172 :); have q174 := (@Transfer.Prog.models_push q50.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Page I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Page I) (fixed ℕ)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I)) (fixed ℕ)) (isnd w)) (ieval r.y b) (fun i => ⟨⟨⟨PUnit.unit, q5 (q20.run (q25.run (q37.run (q46.run
        (q50.run i))))) → ℝ⟩, ℕ⟩, (q38 (q46.run (q50.run i))).2⟩) (fun i => q47 (q50.run i) (q51 i)) q170 q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q144 _ (fun i => (q38 (q46.run (q50.run i))).2 (q47
        (q50.run i) (q51 i))) (@Transfer.Prog.models_empty q50.stage) (Transfer.Prog.rep_read _ _ _ _ _ q163 _ q174) :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q144) _ q175 :);
        have q177 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q145 _ (fun i => Nat.cast ((q38 (q46.run (q50.run i))).2 (q47 (q50.run i) (q51 i)))) q162 q176 :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℤ Int.instMul (zval z) q145) _ q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q146 _ (fun i => Nat.cast (q26 (q37.run (q46.run (q50.run i)))).val * Nat.cast ((q38 (q46.run
        (q50.run i))).2 (q47 (q50.run i) (q51 i)))) q155 q178 :); have q180 := (Transfer.tr_eq _ _ (ieval q54 b) _ _ _ q142 (Transfer.Prog.rep_read _ _ _ _ _ q147 _ q179) :);
        have q185 : (∀ (q181 : ShelfModel.Sample), (((q21 (q25.run (q37.run (q46.run (q50.run q181))))).1, fun y => (q21 (q25.run (q37.run (q46.run (q50.run q181))))).2 y + Nat.cast (q26 (q37.run (q46.run (q50.run q181)))).val * Nat.cast
          ((q38 (q46.run (q50.run q181))).2 y)).2 ∘ q47 (q50.run q181)) (q51 q181) = ((q21 (q25.run (q37.run (q46.run (q50.run q181))))).2 ∘ q47 (q50.run q181)) (q51 q181) + Nat.cast (q26 (q37.run (q46.run (q50.run q181)))).val * Nat.cast
          ((q38 (q46.run (q50.run q181))).2 (q47 (q50.run q181) (q51 q181)))) := (fun (q181 : ShelfModel.Sample) => let q182 := (q25.run (q37.run (q46.run (q50.run q181))) :); let q183 := (q20.run q182 :); (@q0 (q2 q183) (q5 q183) (q7 q183)
        (q21 q182) (q23 q182) (q26 (q37.run (q46.run (q50.run q181)))) (q38 (q46.run (q50.run q181))) (q47 (q50.run q181)) (q51 q181) :) :); (Transfer.doneBase q50.stage _ (Transfer.finish _ _ q180 q185) :) :);
        (Transfer.discharge _ _ _ _ _ q49 q187 :) :); (Transfer.discharge _ _ (Arr r.B q10) _ _ q45 q188 :) :); (Transfer.discharge _ _ (Ray I) _ _ q36 q190 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q23 (@Transfer.Prog.models_empty _) q24)) q191 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20.stage Type ℕ) q193 :) :);
        (Transfer.discharge _ _ (Play I D) _ _ q19 q195 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q196 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q198 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q200 :)
      exact Transfer.doneClose _ _ q202); clear I D r reverb_eval a w n eq z b h; intro capture I D a capture z w capture b); rfl

abbrev Height (c : Clock G) := HFin (c.M^2+1)

namespace Laser
variable {r} {P p B : ℝˢ} {h : G.R}
variable (L : r.Laser P p h) {w : Ray I} (pose : Pose c P B w)
include L

theorem page_y (b) : fits P (r.y b) := fits_iff.mpr (L.bound_y b)
theorem page_z (z) : fits P (r.z z) := fits_iff.mpr (L.bound_z z)

include pose
private theorem sees (a : Play I D) (n : r.B ⟶ᵢ Height c)
    (eq : ∀ b, hval (n b) = isnd w (r.y b)) {k : ℝˢ}
    (abs : |k| = unit c)
    {F : X.Flag} {H : Z.Flag}
    (x : r.sx.Paint (fun i => k * r.read w i) F)
    (z : r.sz.Paint (fun i => k * icomp (isnd w) r.z i) H) :
    Sees hval (r.voice a n) F H k (unit c * B) := by
  intro i t
  obtain ⟨p,xp,hp⟩ := x.cut t
  obtain ⟨q,zq,hq⟩ := z.cut (t - k * hval i - unit c * B)
  rw [xp,zq]
  apply r.momentum
  intro α hα β hβ γ fits
  apply (hq γ).mpr
  rw [←mem_fiber.mp hβ,eq, icomp_apply]
  have a := (hp α).mp hα
  rw [read_eq] at a
  have law := pose.law (L.page α) (L.page_y β) (L.page_z γ) fits
  have e := mul_le_mul_of_nonneg_left law (abs_nonneg k)
  rw [←abs_mul,abs] at e
  linarith only [(abs_le.mp e).2,a]

set_option maxHeartbeats 4000000 in
/-- Ray twist pays static fill on return modulo negligible (group by control delay,
use momentum for cut transport and twist). -/
theorem pay (room : Room c B) (vol : X.dim ≼ₐ[c.d] 1)
    {F} (oak : r.u.Oak F) (a : Play I D) :
    fill (r.eval a) (r.spin w F) ≤ₐ[c.d]
      ravg fun z : c.Time => fill (r.eval (reverb a w z)) F := by
  have : G.Small (Height c) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Hy ℝ) := hnatCast (Clock.M c ^ 2 + 1)
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Tropic.Step.two q5
                                                     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q8 := Tropic.Step.one q5
                                                     have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                     have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                                                     let q12 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                     have q13 := Tropic.X.NF.scale q5 q8 2 q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2)
                                                       (Tropic.X.NF.one q5) q11
                                                     have q16 := fun (q3 : ¬Tropic.Cmp q5 q6 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q3 :); have q14 := (Tropic.X.D.donePos _ _ _ _
                                                       (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q13 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q14) :)
                                                     have q19 := fun (q17 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q17)
                                                     have q20 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q19
                                                     have q21 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                     let q22 : (Hy ℝ) := hnatCast (Clock.M c)
                                                     let q23 := q22 ^ 2
                                                     let q24 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q5 (Scale.v G)))
                                                                                        (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q2) fun h => q22) (Tropic.fork q5 5 (fun h => q23) fun h => Tropic.Step.cost q5 q22)) }
                                                     have q25 := Tropic.spot_intro q5 q24 1 (Scale.v G) 15 rfl rfl
                                                     have q26 := Tropic.spot_intro q5 q24 2 (Tropic.Step.cost q5 (Scale.v G)) 15 rfl rfl
                                                     let q27 := Tropic.Mag.join q5 q22 (Scale.v G)
                                                     have q28 := Tropic.Mag.weak _ _ _ q6 _ _ q25 _ _ q26 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q5 q27)
                                                     have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q28
                                                     have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q8 15 rfl rfl))) _ q29
                                                     have q31 := @Iff.mp _ (¬Tropic.Cmp q5 q22 (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.M_trigger G c))
                                                     have q32 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
                                                     have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q8 15 rfl rfl) _ _ q25 q31 q20 _ q30 q32
                                                     have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q24 0 q8 15 rfl rfl)
                                                     have q35 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.S c)) q22 q8) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                     have q36 := Tropic.Step.prod_nz q5 q22 q22 q23 (Tropic.Op.powTwo q5 q22) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                     have q37 := Tropic.Mag.ofMul q5 q24 q22 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q24 4 q22 15 rfl rfl) q22 (Tropic.Pack.spot (Nat.pow 15 4))
                                                       (Tropic.spot_intro q5 q24 4 q22 15 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q24 5 q23 15 rfl rfl) (Tropic.Op.powTwo q5 q22) q36
                                                     have q38 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q34) _ (Tropic.Mag.ofUnit _ _ q27 _ q37)
                                                     have q39 := Tropic.spot_intro q5 q24 6 (Tropic.Step.cost q5 q22) 15 rfl rfl
                                                     have q40 := Tropic.Mag.leftMark q5 q27 q22 (Scale.v G) (Tropic.Mag.rootMark q5 q27)
                                                     have q41 := Tropic.Mag.marked q5 q24 q27 q22 (Tropic.Pack.spot (Nat.pow 15 6)) q39 q40
                                                     have q42 := Tropic.Mag.times q5 q24 q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q41 2
                                                     have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q49 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q22 _ _ _ 1 1 q10
                                                     have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                                     have q51 := Tropic.X.NF.mul _ q22 q22 q23 _ _ _ (Tropic.Op.powTwo q5 q22) (Tropic.X.NF.atom q5 q22) (Tropic.X.NF.atom q5 q22) q50
                                                     let q52 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                     let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q52
                                                     have q54 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q56 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf
                                                       (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q52)
                                                     let q58 : (Hy ℝ) := hnatCast (Clock.M c ^ 2)
                                                     have q59 := Tropic.Op.aliasEq q5 q58 q23 (Cash.NSARules.nat_pow (Clock.M c) 2)
                                                     have q60 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q52
                                                     have q61 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                                     have q62 := Tropic.X.NF.scale q5 q23 q58 q53 q53 0 1 0 0 rfl q59 q51 q61
                                                     have q63 := Tropic.Op.aliasEq q5 (hnatCast 1) q8 Cash.NSARules.nat_one
                                                     have q64 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                     have q65 := Tropic.X.NF.scale q5 q8 (hnatCast 1) q12 q12 0 1 0 0 rfl q63 (Tropic.X.NF.one q5) q64
                                                     have q66 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q53 q12
                                                     let q67 := q58 + hnatCast 1
                                                     let q68 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q12 q53
                                                     have q69 := Tropic.X.NF.add q5 q58 (hnatCast 1) q67 q53 q12 q68 rfl q62 q65 q66
                                                     have q70 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q12 q53
                                                     have q71 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q64 q61 q70
                                                     have q72 := Tropic.X.NF.scale q5 q67 q2 q68 q68 0 1 0 0 rfl (@Tropic.Op.aliasEq q5 q2 _ (@Cash.NSARules.nat_add _ _)) q69 q71
                                                     have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q75 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                     have q76 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q73 q74 q75
                                                     have q84 := fun (q1 : ¬Scale.Mod G q2) => have q46 := (fun (q44 : Tropic.Cmp q5 q6 q2 q8) => have q45 := (Tropic.Mag.joinOut _ _ _ _ q33 (@Tropic.Mag.forceOut q5 q24 q27 _ q8 _
                                                       (Tropic.spot_intro q5 q24 0 q8 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q24 3 q2 15 rfl rfl) q1 q20 _ (@Tropic.Mag.weak q5 q24 q27 q6 q2 _ (Tropic.spot_intro q5 q24 3 q2 15 rfl rfl) q8 _
                                                       (Tropic.spot_intro q5 q24 0 q8 15 rfl rfl) q44 (@Tropic.Step.cmp_z q5 _ q2 q8 q1) (Tropic.Mag.twoMark q5 q27)) (@Tropic.checked q5 q24 _ 15 rfl rfl)) :);
                                                       (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.X.D.small _ true _ true q8 _ (Tropic.X.NF.one q5) q46 :); have q78 := (fun (q43 : ¬Tropic.Cmp q5 q6 q2 q23) =>
                                                       have q55 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small q5 true q2 true q23 q53 q51 q43) q54 :); have q57 := (Tropic.X.D.plus _ _ _ _ _ _
                                                       (Tropic.X.D.negate _ _ _ _ _ q47 q48) q55 q56 :); have q77 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (Clock.M c ^ 2 + 1)) (Tropic.X.D.doneNeg _ _ _ _ _ q57 q72 q76) :);
                                                       (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1 q77 :) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q24 5 q23 15 rfl rfl)
                                                       (Classical.byContradiction q78) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5 q27) :); have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q24 q27 _
                                                       (@Tropic.Mag.weak q5 q24 q27 q6 q22 _ (Tropic.spot_intro q5 q24 4 q22 15 rfl rfl) _ _ q39 (@Tropic.Step.cost_lb q5 q22) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                       (Tropic.Mag.twoMark q5 q27)) 2) _ q79 :); have q81 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q42 _ q80) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q5 q24 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q24 3 q2 15 rfl rfl) q1 q20 _ q81 (@Tropic.checked q5 q24 _ 15 rfl rfl) :);
                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q82) :)
                                                     exact Classical.byContradiction q84))
  obtain ⟨n,eq⟩ : ∃ n : r.B ⟶ᵢ Height c, ∀ b, hval (n b) = isnd w (r.y b) := by
    have l (b) := room.cap (pose.right (L.page_y b))
    (suffices q0 : ∀ (capture : Type), ∀ {x25 : Type}, ∀ {x26 : ((x25 → ℝ) → ℕ) × ((x25 → ℝ) → ℕ)}, ∀ (x27 : capture → x25 → ℝ), ∀ (x28 : ℕ), (∀ (b : capture), x26.2 (x27 b) ≤ x28 ^ 2) → @Exists (capture → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x28 ^ 2)
       (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun n => ∀ (b : capture), (n b).val = x26.2 (x27 b)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q23 := Arr I (fixed ℝ)
        have q54 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 (Clock.M c)
        let q56 := Clock.M c ^ 2
        let q67 := q56 + 1
        have q132 := fun (q1 : ShelfModel.Stage) => have q130 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 r.B q2) => have q128 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q7 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q7 (@Transfer.tr_std q1 Type ℝ) :); have q9 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q5 i → ℝ) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
          (fixed ℕ) _ (fun i => ℕ) q10 (@Transfer.tr_std q1 Type ℕ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i =>
          (q5 i → ℝ) → ℕ) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q5 i → ℝ) → ℕ) q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q14 :); have q127 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → ((q5 (q16.run i) → ℝ) → ℕ) × ((q5 (q16.run i) → ℝ) → ℕ)) (q18 : Rep q16.stage w q17) => have q19 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ r.B _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q16.run i))
          (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q6 q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q20 (@Transfer.tr_std q16.stage Type ℝ) :);
          have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => q5 (q16.run i) → ℝ) q19 q22 :); have q25 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q125 := (fun (q26 : Reidx q16.stage) (q27 : (i : ShelfModel.Sample) → q2 (q16.run (q26.run i)) → q5 (q16.run (q26.run i)) → ℝ) (q28 : Rep q26.stage r.y q27) => have q123 := (fun
          (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q26.stage (Clock.M c) q29) => have q59 := (fun (q31 : NSA.Obj.El r.B) (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → q2 (q16.run (q26.run (q32.run i))))
          (q34 : Rep q32.stage q31 q33) => have q35 := (@ieval._proof_1 (Page I) (fixed ℕ) (isnd w) (ieval r.y q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q16.run (q26.run (q32.run i))))
          (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q26) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q36 (@Transfer.tr_std q32.stage Type ℝ) :);
          have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q5 (q16.run (q26.run (q32.run i))) → ℝ)
          (@Transfer.Prog.models_empty q32.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q39 (@Transfer.tr_std q32.stage Type ℕ) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ (Meter I) _ (fun i => (q5 (q16.run (q26.run (q32.run i))) → ℝ) → ℕ) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q40) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q5 (q16.run (q26.run (q32.run i))) → ℝ) → ℕ) q41 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2)
          (ProdObj (Meter I) (Meter I)) _ w _ (fun i => q17 (q26.run (q32.run i))) q43 (Rep.reidx (@Rep.reidx _ _ _ w q17 q18 q26) q32) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (Meter I) (Meter I) w) _ q44 :);
          have q46 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Page I) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I)) (fixed ℕ)) (isnd w) (fun i => ⟨⟨PUnit.unit, q5 (q16.run (q26.run (q32.run i))) → ℝ⟩, ℕ⟩) (fun i => (q17 (q26.run (q32.run i))).2) q40 q45 :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ (fun i => q2 (q16.run (q26.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q26) q32) :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => q5 (q16.run (q26.run (q32.run i))) → ℝ) q47 q38 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr r.B q23) _ r.y _ (fun i => q27
          (q32.run i)) q48 (Rep.reidx q28 q32) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) r.B _ q31 _ q33 q49 q34 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 r.B q23 r.y q31) _ q50 :);
          have q52 := (@Transfer.Prog.models_push q32.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Page I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr
          (Page I) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I)) (fixed ℕ)) (isnd w)) (ieval r.y q31) (fun i => ⟨⟨⟨PUnit.unit, q5
          (q16.run (q26.run (q32.run i))) → ℝ⟩, ℕ⟩, (q17 (q26.run (q32.run i))).2⟩) (fun i => q27 (q32.run i) (q33 i)) q46 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (isnd w) (ieval r.y q31)) _
          (fun i => (q17 (q26.run (q32.run i))).2 (q27 (q32.run i) (q33 i))) (@Transfer.Prog.models_empty q32.stage) (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q52) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (Clock.M c) _ (fun i => q29 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q30 q32) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q56 _ (fun i => q29 (q32.run i) ^ 2) q53
          (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q55) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q57 :) :); have q60 := (@Transfer.tr_all q26.stage r.B (fun i => q2 (q16.run (q26.run i))) (fun b => ieval (isnd w)
          (ieval r.y b) ≤ q56) (fun i b => (q17 (q26.run i)).2 (q27 i b) ≤ q29 i ^ 2) (Rep.reidx (Rep.reidx q3 q16) q26) q59 :); have q122 := (fun (q61 : Reidx q26.stage) (q62 : ∀ (i : ShelfModel.Sample) (b : q2 (q16.run (q26.run
          (q61.run i)))), (q17 (q26.run (q61.run i))).2 (q27 (q61.run i) b) ≤ q29 (q61.run i) ^ 2) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ (fun i => q2 (q16.run (q26.run (q61.run i))))
          (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q26) q61) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q56 _ (fun i => q29 (q61.run i) ^ 2)
          (@Transfer.Prog.models_empty q61.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q54 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ _ _ _ q29 q30 q61))) :);
          have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q64 (@Transfer.tr_std q61.stage ℕ 1) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q56 1) _ q65 :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q67 _ (fun i => q29 (q61.run i) ^ 2 + 1) (@Transfer.Prog.models_empty q61.stage) q66 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q68 :);
          have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Height c) _ (fun i => Fin (q29 (q61.run i) ^ 2 + 1)) q63 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q70 :); have q117 := (fun
          (q72 : NSA.Obj.El (Arr r.B (Height c))) (q73 : Reidx q61.stage) (q74 : (i : ShelfModel.Sample) → q2 (q16.run (q26.run (q61.run (q73.run i)))) → Fin (q29 (q61.run (q73.run i)) ^ 2 + 1)) (q75 : Rep q73.stage q72 q74) =>
          have q76 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q26) q61) q73 :); have q115 := (fun (q77 : NSA.Obj.El r.B) (q78 : Reidx q73.stage) (q79 : (i : ShelfModel.Sample) → q2 (q16.run (q26.run (q61.run (q73.run
          (q78.run i)))))) (q80 : Rep q78.stage q77 q79) => have q81 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q61) q73) q78 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q29 (q61.run (q73.run
          (q78.run i)))) (@Transfer.Prog.models_empty q78.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q56 _ (fun i => q29 (q61.run (q73.run (q78.run i))) ^ 2) (@Transfer.Prog.models_empty q78.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q82) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q83 (@Transfer.tr_std q78.stage ℕ 1) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat q56 1) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q67 _ (fun i => q29 (q61.run (q73.run (q78.run i))) ^ 2 + 1) (@Transfer.Prog.models_empty q78.stage) q85 :);
          have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ (fun i => q2 (q16.run (q26.run (q61.run (q73.run (q78.run i)))))) (@Transfer.Prog.models_empty q78.stage) (@Rep.reidx _ q4 _ r.B _ q76 q78) :);
          have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q86 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Height c) _ (fun i => Fin (q29 (q61.run (q73.run (q78.run i))) ^ 2 + 1)) q87 q88 :);
          have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr r.B (Height c)) _ q72 _ (fun i => q74 (q78.run i)) q89 (Rep.reidx q75 q78) :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) r.B _ q77 _ q79 q90 q80 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 r.B (Height c) q72 q77) _ q91 :); have q93 := (@Transfer.Prog.models_push q78.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
          (HFin q67) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q67) (ieval q72 q77) (fun i => ⟨PUnit.unit, q29 (q61.run (q73.run (q78.run i))) ^ 2 + 1⟩) (fun i => q74 (q78.run i) (q79 i)) q86 q92 :);
          have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q67 (ieval q72 q77)) _ q93 :); have q95 := (@ieval._proof_1 (Page I) (fixed ℕ) (isnd w) (ieval r.y q77) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ I _ (fun i => q5 (q16.run (q26.run (q61.run (q73.run (q78.run i)))))) (@Transfer.Prog.models_empty q78.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx
          (Rep.reidx q6 q16) q26) q61) q73) q78) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q96 (@Transfer.tr_std q78.stage Type ℝ) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q5 (q16.run (q26.run (q61.run (q73.run (q78.run i))))) → ℝ) (@Transfer.Prog.models_empty q78.stage) q98 :);
          have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q99 (@Transfer.tr_std q78.stage Type ℕ) :); have q101 := (Rep.reidx (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w _
          (@Rep.reidx _ _ _ w q17 q18 q26) q61) q73) q78 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q5 (q16.run (q26.run (q61.run (q73.run (q78.run i))))) → ℝ) → ℕ)
          (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q100) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q100 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
          (Meter I) _ (fun i => (q5 (q16.run (q26.run (q61.run (q73.run (q78.run i))))) → ℝ) → ℕ) q102 q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj (Meter I) (Meter I)) _ w _ (fun i => q17 (q26.run
          (q61.run (q73.run (q78.run i))))) q104 q101 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (Meter I) (Meter I) w) _ q105 :); have q107 := (@Transfer.Prog.models_push q78.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Page I) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I))
          (fixed ℕ)) (isnd w) (fun i => ⟨⟨PUnit.unit, q5 (q16.run (q26.run (q61.run (q73.run (q78.run i))))) → ℝ⟩, ℕ⟩) (fun i => (q17 (q26.run (q61.run (q73.run (q78.run i))))).2) q100 q106 :); have q108 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q23 _ (fun i => q5 (q16.run (q26.run (q61.run (q73.run (q78.run i))))) → ℝ) q87 q98 :); have q109 := (Rep.reidx (@Rep.reidx _ _ _ r.y _ (@Rep.reidx _ _ _ r.y q27 q28 q61) q73) q78 :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr r.B q23) _ r.y _ (fun i => q27 (q61.run (q73.run (q78.run i)))) q108 q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) r.B _ q77 _ q79 q110 q80 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 r.B q23 r.y q77) _ q111 :); have q113 := (@Transfer.Prog.models_push q78.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Page I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Page I) (fixed ℕ)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I)) (fixed ℕ)) (isnd w)) (ieval r.y q77) (fun i => ⟨⟨⟨PUnit.unit, q5 (q16.run (q26.run (q61.run (q73.run
          (q78.run i))))) → ℝ⟩, ℕ⟩, (q17 (q26.run (q61.run (q73.run (q78.run i))))).2⟩) (fun i => q27 (q61.run (q73.run (q78.run i))) (q79 i)) q107 q112 :); (Transfer.tr_eq _ _ (hval (ieval q72 q77)) (ieval (isnd w) (ieval r.y q77)) _ _ q94
          (Transfer.Prog.rep_read _ _ _ _ _ q95 _ q113) :) :); (@Transfer.tr_all q73.stage r.B (fun i => q2 (q16.run (q26.run (q61.run (q73.run i))))) (fun b => hval (ieval q72 b) = ieval (isnd w) (ieval r.y b)) (fun i b =>
          (q74 i b).val = (q17 (q26.run (q61.run (q73.run i)))).2 (q27 (q61.run (q73.run i)) b)) q76 q115 :) :); have q118 := (@Transfer.tr_ex q61.stage (Arr r.B (Height c)) (fun i => q2 (q16.run (q26.run (q61.run i))) → Fin (q29
          (q61.run i) ^ 2 + 1)) (fun n => ∀ (b : NSA.Obj.El r.B), hval (ieval n b) = ieval (isnd w) (ieval r.y b)) (fun i n => ∀ (b : q2 (q16.run (q26.run (q61.run i)))), (n b).val = (q17 (q26.run (q61.run i))).2 (q27
          (q61.run i) b)) q71 q117 :); have q120 := (fun (q119 : ShelfModel.Sample) => q0 _ _ _ (q62 q119) :); (Transfer.doneBase q61.stage _ (Transfer.finish _ _ q118 q120) :) :); (Transfer.dischargeProof _ _ _ l _ q60 q122 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage Type ℕ) q123 :) :); (Transfer.discharge _ _ (Arr r.B q23) _ _ q25 q125 :) :); (Transfer.discharge _ _ (Ray I) _ _ q15 q127 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 (Type 1) Type) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q130 :)
        exact Transfer.doneClose _ _ q132); clear I r L w pose pay oak a l; intro capture I w capture capture l)
    exact ⟨fun b => ⟨_,Nat.lt_succ_iff.mpr (l b)⟩, fun _ => rfl⟩
  rw [←r.sum_voice _ n]
  simp only [r.reverb_eval _ _ n hval eq]
  have g : Good c hval (r.voice a n) r.u r.v :=
    ⟨by (suffices q0 : ∀ (capture : ℕ), ∀ (i : @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (capture ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))), i.val ≤ capture ^ 2 from (by
            set_option backward.isDefEq.respectTransparency false in
            let q4 := Clock.M c ^ 2
            have q5 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 (Clock.M c)
            let q10 := q4 + 1
            let q14 := HFin q10
            have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.M c) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ q2
              (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 i ^ 2) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q6) :);
              have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q4 1) _ q8 :);
              have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q2 i ^ 2 + 1) (@Transfer.Prog.models_empty q1) q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q27 := (fun
              (q13 : NSA.Obj.El q14) (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Fin (q2 (q15.run i) ^ 2 + 1)) (q17 : Rep q15.stage q13 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2
              (q15.run i) ^ 2) (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q5 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage)
              (@Rep.reidx q1 _ _ _ q2 q3 q15))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q18 (@Transfer.tr_std q15.stage ℕ 1) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
              (@instAddHy._proof_1 ℕ instAddNat q4 1) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q2 (q15.run i) ^ 2 + 1) (@Transfer.Prog.models_empty q15.stage) q20 :);
              have q22 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q14 _ q13 _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q10 q13) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
              (fixed ℕ) _ (hval q13) _ (fun i => (q16 i).val) (@Transfer.Prog.models_empty q15.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q15.run i) ^ 2) q24
              (@Transfer.Prog.rep_read _ _ _ _ _ _ q5 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ _ q2 q3 q15))) :); (Transfer.Prog.tr_readProp _ (fun ρ =>
              ρ.1.2 ≤ ρ.2) _ _ q25 :) :); have q28 := (@Transfer.tr_all q1 q14 (fun i => Fin (q2 i ^ 2 + 1)) (fun i => hval i ≤ q4) (fun i i_1 => i_1.val ≤ q2 i ^ 2) q12 q27 :); have q30 := (Transfer.finish _ _ q28 (fun
              (q29 : ShelfModel.Sample) => q0 (q2 q29)) :); (Transfer.doneBase q1 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
            exact Transfer.doneClose _ _ q33); intro capture); exact fun i => Nat.lt_succ_iff.mp i.isLt,
      fun _ => r.lock _ _ _, by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
                                  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.M c ^ 2 + 1)) J) ‹Plot x›), by exact fun I_1 => Plot.app (Plot.app (legal_voice r I_1) (legal_auto a I_1)) (legal_auto n I_1)⟩
  have bound (i) : (icomp (isnd w) r.z i : ℝˢ) ≤ B * c.M := by
    rw [icomp_apply]; exact pose.right (L.page_z i)
  have pos : 0 < unit c := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                               let q4 : (NSA.Obj.El (fixed ℝ)) := (hnatCast (Clock.M c))⁻¹
                               have q6 := Tropic.Step.inv_good q3 (hnatCast (Clock.M c)) q4 rfl false false
                               have q7 := Tropic.Step.inv_good q3 (hnatCast (Clock.M c)) q4 rfl true false
                               have q8 := Iff.mpr q7 (Cash.NSARules.nat_nonneg (Clock.M c))
                               have q9 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (Clock.S c)) (hnatCast (Clock.M c)) (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                               have q11 := fun (q5 : Tropic.Good q3 true true q4) => Tropic.Step.cmp_z _ _ _ _ q9 (Iff.mp q6 (Tropic.Step.sign_zero _ _ q8 q5))
                               have q12 := @Iff.mpr (0 < unit c) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) q11
                               exact Classical.byContradiction (fun (q1 : ¬0 < unit c) => q1 q12))
  exact g.twist (r.axis w) (r.sz.axis_heat ..) (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                    have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                    have q7 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast
                                                      (Clock.M c)) }) 0 (Tropic.Step.one q4) 9 rfl rfl
                                                    have q8 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q7)
                                                    have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) (hnatCast (Clock.M c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                    have q10 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast
                                                      (Clock.M c)) }) 2 (hnatCast (Clock.M c)) 9 rfl rfl
                                                    have q11 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast
                                                      (Clock.M c)) }) 1 ((hnatCast (Clock.M c))⁻¹) 9 rfl rfl
                                                    have q12 := Tropic.Mag.ofInv _ _ _ _ q10 _ _ q11 (@Eq.refl (Hy ℝ) ((hnatCast (Clock.M c))⁻¹)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                    have q13 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q12)
                                                    have q14 := Tropic.Mag.plus _ _ _ _ q13 _ (@Tropic.Mag.strong q4 _ _ _ _ _ q7 _ _ q10 q9 q6)
                                                    have q15 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q8 2) _ q14
                                                    have q16 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast (Clock.M c)) })
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                      (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                                    have q18 := fun (q1 : ¬Scale.Mod G (unit c)) => have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q11 q1 q6 _ q15 q16 :); (Tropic.Mag.finish _ _ q17 :)
                                                    exact Classical.byContradiction q18))
    (by (set_option backward.isDefEq.respectTransparency false in
         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
         have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) B) (Tropic.fork q4 1 (fun h => B) fun h => Tropic.Step.one q4) }) 1 B 7 rfl rfl
         have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) B) (Tropic.fork q4 1 (fun h => B) fun h => Tropic.Step.one q4) }) 0 (Tropic.Op.sub q4
           (Tropic.Step.one q4) B) 7 rfl rfl
         have q10 := @Iff.mp (1 ≤ B) (Tropic.Good q4 true true (Tropic.Op.sub q4 (Tropic.Step.one q4) B)) (Tropic.Op.leSub q4 (Tropic.Step.one q4) B) (Room.low room)
         have q11 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q4) _ _ _ q9 q10
         have q13 := Tropic.Lin.ofZero _ _ true (Tropic.Step.one q4) _ (@Tropic.Lin.radd q4 _ _ _ q9 B _ q7 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ B))
         have q15 := fun (q1 : ¬0 ≤ unit c * B) => have q6 := (fun (q2 : Tropic.Good q4 true false B) => have q5 := (Tropic.Step.prod_sign q4 ((hnatCast (Clock.M c))⁻¹) B (unit c * B) rfl false false (@Iff.mpr _ _
           (@Tropic.Step.inv_good q4 _ _ rfl _ _) (@trop_hnatCast _)) q2 :); (q1 q5 :) :); have q8 := (Tropic.Lin.ofGood _ _ true (Tropic.Step.one q4) true _ _ q7 (Tropic.Step.sign_cover _ _ q6) :); have q12 := (Tropic.Lin.plus _ _ _ _
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q11 :);
           (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q12) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
         exact Classical.byContradiction q15)) (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                    let q5 := Tropic.Step.one q4
                                                    have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                    let q8 : (Hy ℝ) := hnatCast (Clock.S c)
                                                    have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) q8 q5) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                                                    let q10 : (Hy ℝ) := hnatCast (Clock.M c)
                                                    let q11 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q8) fun h => Tropic.Step.cost q4 q8)) (Tropic.fork q4 4
                                                      (Tropic.fork q4 3 (fun h => q10) fun h => q10⁻¹) (Tropic.fork q4 5 (fun h => B) fun h => unit c * B)) }
                                                    have q12 := Tropic.spot_intro q4 q11 2 (Tropic.Step.cost q4 q8) 13 rfl rfl
                                                    let q13 := Tropic.Mag.join q4 (hnatCast (Clock.q c)) q8
                                                    have q14 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) _ _ q12 (Tropic.Step.cost_lb q4 q8) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                      (Tropic.Mag.twoMark q4 q13)
                                                    have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q14
                                                    have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 13 rfl rfl))) _ q15
                                                    have q17 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
                                                    have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q9 q7 _ q16 q17
                                                    have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 0 q5 13 rfl rfl)
                                                    have q20 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q10 q5) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                    have q21 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q11 3 q10 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 (q10⁻¹) 13 rfl rfl) (@Eq.refl (Hy ℝ) (q10⁻¹))
                                                      (Tropic.Step.cmp_z _ _ _ _ q20)
                                                    have q22 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q21)
                                                    have q23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q19) _ q22
                                                    have q24 := Tropic.spot_intro q4 q11 6 (unit c * B) 13 rfl rfl
                                                    have q29 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q13)
                                                    have q35 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q13)
                                                    have q40 := fun (q1 : ¬Much (hnatCast (Clock.q c)) (unit c * B) 1) => have q26 := (fun (q25 : ¬Tropic.Cmp q4 (hnatCast (Clock.q c)) q5 (unit c * B)) => q1 (@Iff.mpr _ _
                                                      (@Iff.refl _) q25) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q7 :); have q28 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q11 4
                                                      (q10⁻¹) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 B 13 rfl rfl) _ _ q24 rfl q27 :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 13 rfl rfl) _ _ q24
                                                      (Classical.byContradiction q26) q7 q29 :); have q34 := (fun (q31 : Tropic.Good q4 false false B) => have q32 := (Tropic.Step.prod_right q4 (q10⁻¹) B (unit c * B) rfl q31 :);
                                                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q7 q32 :) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 5 B 13 rfl rfl) _ _
                                                      (Tropic.spot_intro q4 q11 0 q5 13 rfl rfl) (Room.mod room) q34 q35 :); have q37 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q28) _ (Tropic.Mag.plus _ _ _ _ q30 _ q36) :);
                                                      have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q10 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                      (@Clock.M_trigger G c))) q7 _ (Tropic.Mag.plus _ _ _ _ q23 _ q37) (@Tropic.checked q4 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q38) :)
                                                    exact Classical.byContradiction q40))
    (L.sees pose a n eq (abs_of_pos pos) (L.warm room pose) (r.sz.warm_paint room bound))
    (L.sees pose a n eq (by rw [abs_neg,abs_of_pos pos]) (L.cold room pose) (r.sz.cold_paint room bound))
    vol oak

theorem spin_oak (room : Room c B) {F} (oak : r.u.Oak F) :
    r.u.Oak (r.spin w F) := by
  refine ⟨(r.axis w).within oak.within,fun a => ((oak.via a).plus ?_).plus ?_⟩
  · intro t
    obtain ⟨p,e,-⟩ := (L.warm room pose).cut t
    rw [e]; exact r.stable_x p a
  · intro t
    obtain ⟨p,e,-⟩ := (L.cold room pose).cut t
    rw [e]; exact r.stable_x p a

end Laser
end Rig
end OAI.NumberTheory.EllipticRank.SAM
