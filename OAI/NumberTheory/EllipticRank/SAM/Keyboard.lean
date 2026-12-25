-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.EllipticRank.SAM.Cool
public import OAI.NumberTheory.EllipticRank.SAM.Mask
public import OAI.NumberTheory.RankCircuits.HX.DimPi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Keys

open scoped Classical
open Mask

variable (X : C.Obj) {k : ℕˢ} [G.Small (HFin k)]

def board : Screen (HFin k) (Stage X k) where
  atSet p := Sub.pi fun i => if i ∈ p then ⊤ else ⊥
  legal_atSet := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pi J) (legal_auto (HFin k) J)) (plot_proof fun i => ‹Scale.Small G (HFin k)›)) (plot_fun fun J_1 r x a => legal_auto X J_1))
                      (plot_fun fun J_1 r x_1 a_1 => plot_ite (Plot.app (legal_truth J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (HFin k) J_1)) (legal_auto (fixed Prop) J_1)) (Plot.app (Plot.asLegal a J_1)
    (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) (legal_auto ⊤ J_1) (legal_auto ⊥ J_1))
  full := by simp; exact Sub.pi_top (by exact fun I => plot_fun fun J r x a => legal_auto X J)
  empty := by simp
  cap h := by
    rw [←Sub.pi_inf (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hU := by rename_i p4_1 p4_2 p4_3 p4_4; exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p4_2 J) a))
                                                                                                 (legal_auto ⊤ J) (legal_auto ⊥ J))
      (hV := by rename_i p4_1 p4_2 p4_3 p4_4; exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p4_3 J) a)) (legal_auto ⊤ J) (legal_auto ⊥ J))]
    congr 1
    funext
    simp only [h]; split_ifs <;> simp_all
  cup h := by
    rw [←Sub.pi_sup (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hU := by rename_i p4_1 p4_2 p4_3 p4_4; exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p4_2 J) a))
                                                                                                 (legal_auto ⊤ J) (legal_auto ⊥ J))
      (hV := by rename_i p4_1 p4_2 p4_3 p4_4; exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p4_3 J) a)) (legal_auto ⊤ J) (legal_auto ⊥ J))]
    congr 1
    funext
    simp only [h]; split_ifs <;> simp_all

theorem image_eval (p : IPred (HFin k)) (i : HFin k) :
    (Hom.eval _ i).image ((board X).atSet p) = if i ∈ p then ⊤ else ⊥ :=
  Hom.image_eval_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J)
    (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p J) a)) (legal_auto ⊤ J) (legal_auto ⊥ J)) ..

def early (i : Stop k) : IPred (HFin k) := @Transfer.Prog.read (@Sigma ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% ρ.2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) (fun ρ => Fin
  (delta% (delta% ρ.1).2) → Prop) (fun ρ a => a.val < (delta% ρ.2).val) (@Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% ρ.2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Stop k)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) i) (IPred (HFin k)) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :);
                                                  have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 i + 1)
                                                  (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q2
                                                  (q9.run i) + 1)) (q11 : Rep q9.stage i q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                                  (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.2 + 1)) (Stop k) _ i _ q10 q12 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                  Fin ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 (q9.run i)))
                                                  (@Transfer.Prog.models_empty q9.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q15
                                                  (@Transfer.tr_std q9.stage Type Prop) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q18 := (@Transfer.Prog.fits q9.stage
                                                  ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (ρ.2 + 1)) (fun ρ => Fin ρ.1.2 → Prop) (fun ρ a => a.val < ρ.2.val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (Stop k)
                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) i) (IPred (HFin k)) (fun i => ⟨⟨PUnit.unit, q2 (q9.run i)⟩, q10 i⟩) q13 q17 :);
                                                  (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.discharge _ _ (Stop k) _ _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
                                                exact Transfer.doneClose _ _ q22))

omit [G.Small (HFin k)] in
@[simp] theorem mem_early (a : HFin k) (i : Stop k) :
    a ∈ early i ↔ hval a < hval i := by (suffices q0 : ∀ {k : ℕ} (i : Fin (k + 1)) (a : Fin k), (fun a => a.val < i.val) a ↔ a.val < i.val from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            let q7 := k + 1
                                            have q18 := @ieval._proof_1 (HFin k) (fixed Prop) (early i) a
                                            have q39 := fun (q21 : ShelfModel.Stage) => have q37 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q21 k q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i =>
                                              q22 i + 1) (@Transfer.Prog.models_empty q21) (@Transfer.Prog.rep_read q21 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push q21 _ _ _ _ _ _ _
                                              (@Transfer.Prog.models_push q21 (PUnit.{1}) _ _ _ k _ q22 (@Transfer.Prog.models_empty q21) q23) (@Transfer.tr_std q21 ℕ _))) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              Fin ρ.2) _ _ q24 :); have q36 := (fun (q26 : Reidx q21) (q27 : (i : ShelfModel.Sample) → Fin (q22 (q26.run i) + 1)) (q28 : Rep q26.stage i q27) => have q29 := (Transfer.Prog.models_push _
                                              (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q22 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q23 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.2 + 1))
                                              (Stop k) _ i _ q27 q29 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                              (HFin k) _ (fun i => Fin (q22 (q26.run i))) (@Transfer.Prog.models_empty q26.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                              (fun i => Prop) q32 (@Transfer.tr_std q26.stage Type Prop) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q35 := (@Transfer.Prog.fits q26.stage
                                              ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (ρ.2 + 1)) (fun ρ => Fin ρ.1.2 → Prop) (fun ρ a => a.val < ρ.2.val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (Stop k)
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) i) (IPred (HFin k)) (fun i => ⟨⟨PUnit.unit, q22 (q26.run i)⟩, q27 i⟩) q30 q34 :);
                                              (Transfer.doneBase q26.stage _ q35 :) :); (Transfer.discharge _ _ (Stop k) _ _ q25 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℕ) q37 :)
                                            have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :);
                                              have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i + 1)
                                              (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q59 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q2
                                              (q10.run i) + 1)) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
                                              (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q58 := (fun (q15 : Reidx q10.stage) (q16 : (i : ShelfModel.Sample) → Fin (q2 (q10.run
                                              (q15.run i)))) (q17 : Rep q15.stage a q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 (q10.run (q15.run i))))
                                              (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ k _
                                              (Rep.reidx q3 q10) q15))) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q19 (@Transfer.tr_std q15.stage Type Prop) :);
                                              have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _
                                              (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx q3 q10) q15)) (@Rep.reidx _ _ _ i q11 q12 q15)) :); have q41 := (@Transfer.Prog.models_push q15.stage
                                              ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin k) (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) (fixed Prop)) (early i) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q10.run (q15.run i)))⟩, Prop⟩)
                                              (fun i a => a.val < (q11 (q15.run i)).val) q20 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin k) _ a _ q16 q41 q17 :); have q43 := (Transfer.Prog.models_push _
                                              (fun ρ => Prop) (fixed Prop) _ (ieval (early i) a) _ (fun i => (q16 i).val < (q11 (q15.run i)).val) (@Transfer.Prog.models_empty q15.stage) (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q42) :);
                                              have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q10.run (q15.run i)))
                                              (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q10) q15) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin k) _ a _ q16 q45 q17 :);
                                              have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k a) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval a) _ (fun i => (q16 i).val)
                                              (@Transfer.Prog.models_empty q15.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q10.run (q15.run i)) + 1)
                                              (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q45
                                              (@Transfer.tr_std _ ℕ _))) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ i _ (fun i => q11 (q15.run i)) q49 (Rep.reidx q12 q15) :);
                                              have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 i) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q11
                                              (q15.run i)).val) q48 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q52 :); have q56 := (fun (q54 : ShelfModel.Sample) => @q0 (q2 (q10.run (q15.run q54))) (q11
                                              (q15.run q54)) (q16 q54) :); have q57 := (Transfer.finish _ _ (Transfer.tr_iff (a ∈ early i) _ _ _ q44 q53) q56 :); (Transfer.doneBase q15.stage _ q57 :) :); (Transfer.discharge _ _
                                              (HFin k) _ _ q14 q58 :) :); (Transfer.discharge _ _ (Stop k) _ _ q9 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q60 :)
                                            exact Transfer.doneClose _ _ q62); clear k mem_early a i; intro k i a); rfl

def left (i : Stop k) := (board X).atSet (early i)
def right (i : Stop k) := (board X).atSet (¬ₚearly i)
/-- Columns among first i but past first j. -/
def band (j i : Stop k) := left X i ⊓ right X j

theorem legal_left : Legal (left X (k:=k)) := by unfold left; (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1
                                                               let q22 := fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin (ρ.2 + OfNat.ofNat (nat_lit 1))
                                                               have q31 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                               exact fun (q1 : Probe) => have q35 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (Stop k)) (q5 : Plot q4) =>
                                                                 have q6 := (@Screen.legal_atSet G kx C (HFin k) (Stage X k) (board X) q2 :); have q30 := (fun (q7 : NSA.Obj.El q2.obj) => have q29 := (fun (q8 : ShelfModel.Stage) =>
                                                                 have q27 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q8 k q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q9
                                                                 (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q8 ℕ 1) :);
                                                                 have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _
                                                                 (fun i => q9 i + 1) (@Transfer.Prog.models_empty q8) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q26 := (fun (q16 : Reidx q8)
                                                                 (q17 : (i : ShelfModel.Sample) → Fin (q9 (q16.run i) + 1)) (q18 : Rep q16.stage (q4 q7) q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin ((fun i => q9 (q16.run i)) i)) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx q8 _ _ k q9 q10 q16))) :); have q20 := (Transfer.Prog.models_push _
                                                                 (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q19 (@Transfer.tr_std q16.stage Type Prop) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                 ρ.1.2 → ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q9 (q16.run i)) (@Transfer.Prog.models_empty q16.stage)
                                                                 (Rep.reidx q10 q16) :); have q24 := (Transfer.Prog.models_push _ q22 (Stop k) _ (q4 q7) _ q17 q23 q18 :); have q25 := (@Transfer.Prog.fits q16.stage (Sigma q22) (fun ρ =>
                                                                 Fin ρ.1.2 → Prop) (fun ρ a => a.val < ρ.2.val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) q22 (Stop k) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                 (fixed ℕ) Transfer.Prog.empty k) (q4 q7)) (IPred (HFin k)) (fun i => ⟨⟨PUnit.unit, (fun i => q9 (q16.run i)) i⟩, q17 i⟩) q24 q21 :); (Transfer.doneBase q16.stage _ q25 :) :);
                                                                 (Transfer.discharge _ _ (Stop k) _ _ q15 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℕ) q27 :) :); (Transfer.doneClose _ _ q29 :) :);
                                                                 have q32 := (@legal_auto _ _ _ q31 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q2 :); have q33 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q30
                                                                 (Transfer.Prog.plot_push _ q22 q32 q5) :); (@Plot.app _ _ _ _ _ _ _ _ q6 (fun i => early (q4 i)) q33 :) :);
                                                                 (@plot_fun q1 (fun i => NSA.Obj.El (Stop k)) (fun i x => Obj.Sub (Stage X k)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn (Stop k)) (fun i x =>
                                                                    Sub.instLawZoneSpace) (fun i i_1 => (board X).atSet (early i_1)) q35 :))
theorem legal_right : Legal (right X (k:=k)) := by unfold right; (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1
                                                                  have q9 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                  let q26 := fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin (ρ.2 + OfNat.ofNat (nat_lit 1))
                                                                  have q35 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                                  exact fun (q1 : Probe) => have q40 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (Stop k)) (q5 : Plot q4) =>
                                                                    have q6 := (@Screen.legal_atSet G kx C (HFin k) (Stage X k) (board X) q2 :); have q8 := (fun (q7 : NSA.Obj.El q2.obj) => @inv._proof_1 (HFin k) (early (q4 q7)) :);
                                                                    have q10 := (@legal_auto _ _ _ q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) q2 :); have q34 := (fun
                                                                    (q11 : NSA.Obj.El q2.obj) => have q33 := (fun (q12 : ShelfModel.Stage) => have q31 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12 k q13) =>
                                                                    have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q13 (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                    (fixed ℕ) _ 1 _ (fun i => 1) q15 (@Transfer.tr_std q12 ℕ 1) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q16 :);
                                                                    have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q13 i + 1) (@Transfer.Prog.models_empty q12) q17 :);
                                                                    have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q30 := (fun (q20 : Reidx q12) (q21 : (i : ShelfModel.Sample) → Fin (q13 (q20.run i) + 1))
                                                                    (q22 : Rep q20.stage (q4 q11) q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin ((fun i => q13
                                                                    (q20.run i)) i)) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _
                                                                    (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx q12 _ _ k q13 q14 q20))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                    (fixed Prop) _ (fun i => Prop) q23 (@Transfer.tr_std q20.stage Type Prop) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :);
                                                                    have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q13 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q14 q20) :);
                                                                    have q28 := (Transfer.Prog.models_push _ q26 (Stop k) _ (q4 q11) _ q21 q27 q22 :); have q29 := (@Transfer.Prog.fits q20.stage (Sigma q26) (fun ρ => Fin ρ.1.2 → Prop)
                                                                    (fun ρ a => a.val < ρ.2.val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) q26 (Stop k) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (q4 q11))
                                                                    (IPred (HFin k)) (fun i => ⟨⟨PUnit.unit, (fun i => q13 (q20.run i)) i⟩, q21 i⟩) q28 q25 :); (Transfer.doneBase q20.stage _ q29 :) :); (Transfer.discharge _ _
                                                                    (Stop k) _ _ q19 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q31 :) :); (Transfer.doneClose _ _ q33 :) :);
                                                                    have q36 := (@legal_auto _ _ _ q35 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q2 :); have q37 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q34
                                                                    (Transfer.Prog.plot_push _ q26 q36 q5) :); have q38 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => early (q4 i)) q10 q37 :);
                                                                    (@Plot.app _ _ _ _ _ _ _ _ q6 (fun i => inv (early (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q38) :) :);
                                                                    (@plot_fun q1 (fun i => NSA.Obj.El (Stop k)) (fun i x => Obj.Sub (Stage X k)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn (Stop k)) (fun i x =>
                                                                       Sub.instLawZoneSpace) (fun i i_1 => (board X).atSet (inv (early i_1))) q40 :))

theorem legal_band : Legal (band X (k:=k)) := by unfold band; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_inf J_1) (legal_auto (Stage X k) J_1)) (Plot.app
                                                   (legal_left X J_1) a_1)) (Plot.app (legal_right X J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))

theorem mono {i j : Stop k} (le : hval j ≤ hval i) : left X j ≤ left X i :=
  (board X).mono (by simp; exact fun _ h => h.trans_le le)

theorem full : left X (finalStop k) = ⊤ :=
  (board X).all (by (suffices q0 : ∀ {x7 : ℕ}, ∀ (a : Fin x7), (fun (a : Fin x7) => @LT.lt Nat instLTNat (@Fin.val x7 a) (@Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x7 (@OfNat.ofNat Nat (nat_lit 1)
                       (@One.toOfNat1 Nat Nat.instOne))) (Fin.last x7))) a from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q10 := finalStop k
                        have q37 := fun (q16 : ShelfModel.Stage) => have q35 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q16 k q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q17
                          (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q16 ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@instAddHy._proof_1 ℕ instAddNat k 1) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q17 i + 1) (@Transfer.Prog.models_empty q16) q21 :);
                          have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q34 := (fun (q24 : Reidx q16) (q25 : (i : ShelfModel.Sample) → Fin (q17 (q24.run i) + 1)) (q26 : Rep q24.stage q10 q25) =>
                          have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q17 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q18 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                          Fin (ρ.2 + 1)) (Stop k) _ q10 _ q25 q27 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                          (HFin k) _ (fun i => Fin (q17 (q24.run i))) (@Transfer.Prog.models_empty q24.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q30
                          (@Transfer.tr_std q24.stage Type Prop) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (@Transfer.Prog.fits q24.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (ρ.2 + 1))
                          (fun ρ => Fin ρ.1.2 → Prop) (fun ρ a => a.val < ρ.2.val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (Stop k) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q10)
                          (IPred (HFin k)) (fun i => ⟨⟨PUnit.unit, q17 (q24.run i)⟩, q25 i⟩) q28 q32 :); (Transfer.doneBase q24.stage _ q33 :) :); (Transfer.discharge _ _ (Stop k) _ _ q23 q34 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q35 :)
                        have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q45 := (fun (q6 : NSA.Obj.El (HFin k)) (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Fin (q2
                          (q7.run i))) (q9 : Rep q7.stage q6 q8) => have q11 := (@ieval._proof_1 (HFin k) (fixed Prop) (early q10) q6 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q7.run i))
                          (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                          (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                          (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q7.stage Type Prop) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (finalStop._proof_1 k) _ q12 :); have q39 := (@Transfer.Prog.models_push q7.stage
                          ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (Stop k) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q10 (fun i => ⟨PUnit.unit, q2 (q7.run i)⟩) (fun i => Fin.last (q2
                          (q7.run i))) q12 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q39 :); have q41 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                          ρ.1.2 → ρ.2) (Arr (HFin k) (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                          (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) (fixed Prop)) (early q10) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q7.run i))⟩, Prop⟩) (fun i a => a.val < (Fin.last (q2 (q7.run i))).val) q15 q40 :);
                          have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin k) _ q6 _ q8 q41 q9 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (early q10) q6) _ (fun i =>
                          (q8 i).val < (Fin.last (q2 (q7.run i))).val) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q42) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q43 :) :);
                          have q46 := (@Transfer.tr_all q1 (HFin k) (fun i => Fin (q2 i)) (fun a => a ∈ early q10) (fun i a => a.val < (Fin.last (q2 i)).val) q5 q45 :); have q48 := (Transfer.finish _ _ q46 (fun (q47 : ShelfModel.Sample) =>
                          @q0 (q2 q47)) :); (Transfer.doneBase q1 _ q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q49 :)
                        exact Transfer.doneClose _ _ q51); rename_i qc0; clear k qc0 full; intro k); exact fun i => i.isLt)

theorem empty {i : Stop k} (e : hval i = 0) : left X i = ⊥ :=
  (board X).none (by (suffices q0 : ∀ {k : ℕ} {i : Fin (k + 1)}, i.val = 0 → ∀ (a : Fin k), ¬(fun a => a.val < i.val) a from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q7 := k + 1
                         have q49 := fun (q31 : ShelfModel.Stage) => have q47 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 k q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q32 i + 1)
                           (@Transfer.Prog.models_empty q31) (@Transfer.Prog.rep_read q31 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push q31 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q31
                           (PUnit.{1}) _ _ _ k _ q32 (@Transfer.Prog.models_empty q31) q33) (@Transfer.tr_std q31 ℕ _))) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q46 := (fun (q36 : Reidx q31)
                           (q37 : (i : ShelfModel.Sample) → Fin (q32 (q36.run i) + 1)) (q38 : Rep q36.stage i q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q32 (q36.run i))
                           (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q33 q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.2 + 1)) (Stop k) _ i _ q37 q39 q38 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           Fin ρ.2) _ _ q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q32 (q36.run i))) (@Transfer.Prog.models_empty q36.stage) q41 :);
                           have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q42 (@Transfer.tr_std q36.stage Type Prop) :); have q44 := (Transfer.Prog.rep_readType _
                           (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q45 := (@Transfer.Prog.fits q36.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (ρ.2 + 1)) (fun ρ => Fin ρ.1.2 → Prop) (fun ρ a => a.val < ρ.2.val) (Transfer.Prog.push
                           ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (Stop k) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) i) (IPred (HFin k)) (fun i => ⟨⟨PUnit.unit, q32 (q36.run i)⟩, q37 i⟩) q40 q44 :);
                           (Transfer.doneBase q36.stage _ q45 :) :); (Transfer.discharge _ _ (Stop k) _ _ q35 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q47 :)
                         have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@instAddHy._proof_1 ℕ instAddNat k 1) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :);
                           have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q60 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q2 (q10.run i) + 1)) (q12 : Rep q10.stage i q11) =>
                           have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                           (fixed ℕ) _ 1 _ (fun i => 1) q13 (@Transfer.tr_std q10.stage ℕ 1) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q14 :); have q16 := (Transfer.Prog.models_push _
                           (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q10.run i) + 1) (@Transfer.Prog.models_empty q10.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ i _ q11 q16 q12 :);
                           have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 i) _ q17 :); have q19 := (Transfer.tr_eq _ _ (hval i) _ _ _ q18 (@Transfer.tr_std q10.stage ℕ 0) :); have q59 := (fun (q20 : Reidx q10.stage)
                           (q21 : ∀ (i : ShelfModel.Sample), (q11 (q20.run i)).val = 0) => have q55 := (fun (q22 : NSA.Obj.El (HFin k)) (q23 : Reidx q20.stage) (q24 : (i : ShelfModel.Sample) → Fin (q2 (q10.run (q20.run (q23.run i)))))
                           (q25 : Rep q23.stage q22 q24) => have q26 := (@ieval._proof_1 (HFin k) (fixed Prop) (early i) q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q10.run (q20.run
                           (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q23) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :);
                           have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 (q10.run (q20.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q28 :);
                           have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q29 (@Transfer.tr_std q23.stage Type Prop) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
                           (Transfer.doneClose _ _ q49) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q27 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q11 q12 q20) q23)) :); have q51 := (@Transfer.Prog.models_push q23.stage
                           ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin k) (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) (fixed Prop)) (early i) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q10.run (q20.run (q23.run i))))⟩, Prop⟩) (fun i a =>
                           a.val < (q11 (q20.run (q23.run i))).val) q30 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin k) _ q22 _ q24 q51 q25 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Prop)
                           (fixed Prop) _ (ieval (early i) q22) _ (fun i => (q24 i).val < (q11 (q20.run (q23.run i))).val) (@Transfer.Prog.models_empty q23.stage) (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q52) :);
                           have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q53 :); (Transfer.tr_not (q22 ∈ early i) _ q54 :) :); have q56 := (@Transfer.tr_all q20.stage (HFin k) (fun i => Fin (q2 (q10.run (q20.run i))))
                           (fun a => a ∉ early i) (fun i a => ¬a.val < (q11 (q20.run i)).val) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ k _
                           (Rep.reidx q3 q10) q20))) q55 :); have q58 := (Transfer.finish _ _ q56 (fun (q57 : ShelfModel.Sample) => q0 (q21 q57)) :); (Transfer.doneBase q20.stage _ q58 :) :);
                           (Transfer.dischargeProof _ _ _ e _ q19 q59 :) :); (Transfer.discharge _ _ (Stop k) _ _ q9 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q61 :)
                         exact Transfer.doneClose _ _ q63); rename_i qc0; clear k qc0 empty i e; intro k i e); omega)

theorem apart (i : Stop k) : left X i ⊓ right X i = ⊥ :=
  ((board X).cap (t:=IPred.emptyP) (by simp)).symm.trans (board X).empty

theorem cover (i : Stop k) : left X i ⊔ right X i = ⊤ :=
  ((board X).cup (t:=IPred.fullP) (by simp; grind)).symm.trans (board X).full

theorem left_dim (i : Stop k) :
    (left X i).dim = index G i * X.dim := by
  let f (n : ℕˢ) := G.res (min n (hval i) : ℕˢ) * X.dim
  have m n : G.Mod (min n (hval i) : ℕˢ) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 : (Hy ℝ) := hnatCast (min n (hval i))
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.two q5
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q8 := Tropic.Step.one q5
     have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
     have q12 := Tropic.X.NF.scale q5 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q11
     have q15 := fun (q3 : ¬Tropic.Cmp q5 q6 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q3 :); have q13 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q12 :);
       (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q13) :)
     have q18 := fun (q16 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q16)
     have q19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18
     let q21 : (Hy ℝ) := hnatCast (hval i)
     let q22 : (Hy ℝ) := hnatCast (min n (hval i))
     let q23 := min (hnatCast n) q21
     have q24 := Tropic.Op.aliasEq q5 q22 q23 (Cash.NSARules.nat_min n (hval i))
     let q25 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     have q26 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q25
     have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
     let q28 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q25
     have q29 := Tropic.X.NF.scale q5 q23 q22 q28 q28 0 1 0 0 (@Eq.refl Bool true) q24 (Tropic.X.NF.atom q5 q23) q27
     have q30 := Tropic.X.D.good q5 true q2 false q22 q28 q29 (trop_hnatCast (min n (hval i)))
     have q31 := Tropic.Op.aliasEq q5 q2 q23 (Cash.NSARules.nat_min n (hval i))
     have q32 := Tropic.X.NF.scale q5 q23 q2 q28 q28 0 1 0 0 rfl q31 (Tropic.X.NF.atom q5 q23) q27
     let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q35 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q28
     let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q33
     let q37 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q33
     have q38 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) q36 q28 q37 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q28 q34 q35
     have q39 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q22 q21) q29 (Tropic.X.NF.atom q5 q21) q38
     have q40 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (min n (hval i)) (hval i)
     have q41 := @min_le_right (NSA.Obj.El (fixed ℕ)) instLinearOrderHy n (hval i)
     have q42 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q22 q21)) q40 q41
     have q43 := Tropic.X.D.good _ _ (Tropic.Op.sub q5 q21 q23) _ _ _ q39 q42
     have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q45 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     let q46 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q25
     have q47 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q36 q28 q37 q46 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q34 q44 q45
     have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q49 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q37
     have q50 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q5) q37 q46 q28 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q37 q48 q49
     have q51 := Tropic.X.NF.sub q5 q21 q23 (Tropic.Op.sub q5 q21 q23) q37 q28 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q37 q46) (Tropic.Op.subRow q5 q21 q23) (Tropic.X.NF.atom q5 q21) (Tropic.X.NF.atom q5 q23) q50
     have q52 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q43 q47) q51
     have q53 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q46
     have q54 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q5) q37 q46 q36 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q46 q34 q53
     have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q61 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => q21) }
     have q64 := Tropic.checked q5 q61 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q66 := fun (q1 : ¬Scale.Mod G q2) => have q59 := (fun (q20 : ¬Tropic.Cmp q5 q6 q2 q21) => have q55 := (Tropic.X.D.small q5 true q2 true q21 q37 (Tropic.X.NF.atom q5 q21) q20 :); have q57 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate q5 true q2 q37 q36 q55 q56) (Tropic.X.D.good _ _ q2 _ _ _ q51 q52) q54 :); have q58 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q30 q32) (Tropic.X.D.doneNeg _ _ _ _ _ q57 q32 q48) :);
       (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1 q58 :) :); have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q61 2 q21 7 rfl rfl) _ _ (Tropic.spot_intro q5 q61 0 q8 7 rfl rfl) (@stop_mod _ _ qi1 i) q60 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q61 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q61 2 q21 7 rfl rfl) (Classical.byContradiction q59) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
       have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q61 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q5 q61 1 q2 7 rfl rfl) q1 q19 _ (Tropic.Mag.plus _ _ _ _ q62 _ q63) q64 :); (Tropic.Mag.finish _ _ q65 :)
     exact Classical.byContradiction q66)
  have lf : Legal f := by
    let r := fun n => G.res (min n (hval i) : ℕˢ)
    have : Legal r := G.legal_res_of_mod (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
      (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
      ℕ) (legal_auto Transfer.Prog.empty J) a) (legal_auto (hval i) J))))) m
    change Legal (fun n => r n * X.dim)
    exact fun I =>
            plot_fun fun J r_1 x a =>
              Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (this J) a)) (legal_auto (dim X) J)
  rw [show index G i * X.dim = f k - f 0 by
    simp [index,f,min_eq_right (stop_le i)] , ←lf.sum_step]

  change (Sub.pi _).dim = _
  rw [Sub.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const (early i) J) a)) (legal_auto ⊤ J)
                                                                                              (legal_auto ⊥ J)) _]
  (suffices q0 : ∀ (i_1 : NSA.Obj.El (HFin k)), Sub.dim (kx := kx) (C := C) (X := X) (if i_1 ∈ early i then ⊤ else ⊥) = f (hval i_1 + OfNat.ofNat (nat_lit 1)) - f (hval i_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin k)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q1 :); have q5 := (@legal_ieval_const (HFin k) (fixed Prop) (early i) q1 :);
        have q6 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C X) ⊤ q1 :); have q7 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C X) ⊥ q1 :); have q8 := (plot_ite (Plot.app (legal_truth q1) (Plot.app q5 q3)) q6 q7 :);
        (Plot.app (Plot.app (@Sub.legal_dim G kx C q1) q4) q8 :)
      have q11 := @legal_fun (NSA.Obj.El (HFin k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i_1 : NSA.Obj.El
        (HFin k)) => Sub.dim (kx := kx) (C := C) (X := X) (if i_1 ∈ early i then ⊤ else ⊥)) q10
      have q12 := @Scale.small_hFinite _ _ qi1
      have q13 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin k))) (@Scale.Small.testable _ _ qi1)
      have q14 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q13
      have q15 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin k)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin k)))) (fun (i_1 : NSA.Obj.El (HFin k)) => Sub.dim (kx := kx) (C := C) (X := X)
        (if i_1 ∈ early i then ⊤ else ⊥)) q11
      have q26 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      have q34 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El (HFin k)) (q19 : Plot q18) => have q22 := (fun (q20 : NSA.Obj.El q17.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q18 q20)) 1 :); have q23 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q17 :); have q25 := (fun (q24 : NSA.Obj.El q17.obj) => @hval._proof_1 k (q18 q24) :); have q27 := (@legal_auto _ _ _ q26 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty k) q17 :); have q28 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q27 q19 :); have q29 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q18 i)) q23
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q28) :); have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q17 :); have q31 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q29 q30) :);
        have q32 := (Plot.app (@Scale.legal_sub G q17) (Plot.app (lf q17) q31) :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ (lf q17) (fun i => hval (q18 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q28) :); (Plot.app q32 q33 :)
      have q35 := @legal_fun (NSA.Obj.El (HFin k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f
        (hval i + 1) - f (hval i)) q34
      have q36 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin k)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin k)))) (fun i => f (hval i + 1) - f (hval i)) q35
      have q37 := @instSupportCount (HFin k) (HFinset.univ (HFin k))
      have q38 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ q37
      have q39 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q16 q36 True.intro q0)); intro j
  unfold f; simp only [mem_early]; split
  · next h =>
      rw [min_eq_left (show hval j+1 ≤ _ by (suffices q0 : ∀ {k : ℕ} (j : Fin k) (i : Fin (k + 1)), j.val < i.val → j.val + 1 ≤ i.val from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q12 := k + 1
                                                have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q45 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                                  (q6.run i))) (q8 : Rep q6.stage j q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                                  (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q6.stage ℕ 1) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@instAddHy._proof_1 ℕ instAddNat k 1) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q2 (q6.run i) + 1)
                                                  (@Transfer.Prog.models_empty q6.stage) q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q44 := (fun (q15 : Reidx q6.stage)
                                                  (q16 : (i : ShelfModel.Sample) → Fin (q2 (q6.run (q15.run i)) + 1)) (q17 : Rep q15.stage i q16) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k j) _
                                                  (@Transfer.Prog.models_push _ _ _ _ _ j _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx q3 q6) q15))
                                                  (@Rep.reidx _ _ _ j q7 q8 q15)) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q7 (q15.run i)).val)
                                                  (@Transfer.Prog.models_empty q15.stage) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx q3 q6) q15)) (@Transfer.tr_std _ ℕ _)) :);
                                                  have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q2 (q6.run (q15.run i)) + 1) (@Transfer.Prog.models_empty q15.stage) q20 :);
                                                  have q22 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q12) _ i _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q12 i) _ q22 :);
                                                  have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q16 i).val) q19 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :);
                                                  have q43 := (fun (q26 : Reidx q15.stage) (q27 : ∀ (i : ShelfModel.Sample), (q7 (q15.run (q26.run i))).val < (q16 (q26.run i)).val) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                  (fixed ℕ) _ k _ (fun i => q2 (q6.run (q15.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q15) q26) :);
                                                  have q29 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin k) _ j _ (fun i => q7 (q15.run (q26.run i))) q28 (Rep.reidx (Rep.reidx q8 q15) q26) :);
                                                  have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k j) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q7 (q15.run
                                                  (q26.run i))).val) (@Transfer.Prog.models_empty q26.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q31 (@Transfer.tr_std q26.stage ℕ 1) :);
                                                  have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval j) 1) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j + 1) _
                                                  (fun i => (q7 (q15.run (q26.run i))).val + 1) (@Transfer.Prog.models_empty q26.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q2 (q6.run
                                                  (q15.run (q26.run i))) + 1) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _
                                                  (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q28 (@Transfer.tr_std q26.stage ℕ 1))) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q12) _ i _ (fun i => q16
                                                  (q26.run i)) q35 (Rep.reidx q17 q26) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q12 i) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                  (hval i) _ (fun i => (q16 (q26.run i)).val) q34 q37 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :); have q41 := (fun (q40 : ShelfModel.Sample) => q0 _ _
                                                  (q27 q40) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q39 q41) :) :); (Transfer.dischargeProof _ _ _ h _ q25 q43 :) :); (Transfer.discharge _ _ (Stop k) _ _ q14 q44 :) :);
                                                  (Transfer.discharge _ _ (HFin k) _ _ q5 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :)
                                                exact Transfer.doneClose _ _ q48); rename_i qc0; clear k qc0 left_dim i f m lf j h; intro k j i h); omega),
        min_eq_left h.le,hnatCast_add, hnatCast_one,Scale.res_add]
      · rw [Sub.dim_top, Scale.res_one]; ring
      · simpa [min_eq_left h.le] using m (hval j)
      · (set_option backward.isDefEq.respectTransparency false in
         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
         let q4 := Tropic.Step.one q3
         let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
         have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3 (Scale.v G) q4 q4 q1) _
           (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
         exact Classical.byContradiction q7)
  · next h =>
      rw [min_eq_right (show _ ≤ hval j+1 by (suffices q0 : ∀ {k : ℕ} (j : Fin k) (i : Fin (k + 1)), ¬j.val < i.val → i.val ≤ j.val + 1 from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 let q12 := k + 1
                                                 have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q47 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                                   (q6.run i))) (q8 : Rep q6.stage j q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                                   (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q6.stage ℕ 1) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@instAddHy._proof_1 ℕ instAddNat k 1) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q2 (q6.run i) + 1)
                                                   (@Transfer.Prog.models_empty q6.stage) q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q46 := (fun (q15 : Reidx q6.stage)
                                                   (q16 : (i : ShelfModel.Sample) → Fin (q2 (q6.run (q15.run i)) + 1)) (q17 : Rep q15.stage i q16) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k j) _
                                                   (@Transfer.Prog.models_push _ _ _ _ _ j _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx q3 q6) q15))
                                                   (@Rep.reidx _ _ _ j q7 q8 q15)) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q7 (q15.run i)).val)
                                                   (@Transfer.Prog.models_empty q15.stage) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx q3 q6) q15)) (@Transfer.tr_std _ ℕ _)) :);
                                                   have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q2 (q6.run (q15.run i)) + 1) (@Transfer.Prog.models_empty q15.stage) q20 :);
                                                   have q22 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q12) _ i _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q12 i) _ q22 :);
                                                   have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q16 i).val) q19 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :);
                                                   have q44 := (fun (q26 : Reidx q15.stage) (q27 : ∀ (i : ShelfModel.Sample), ¬(q7 (q15.run (q26.run i))).val < (q16 (q26.run i)).val) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                   (fixed ℕ) _ k _ (fun i => q2 (q6.run (q15.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q15) q26) :);
                                                   have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q28 (@Transfer.tr_std q26.stage ℕ 1) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@instAddHy._proof_1 ℕ instAddNat k 1) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q2 (q6.run (q15.run (q26.run i))) + 1)
                                                   (@Transfer.Prog.models_empty q26.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q12) _ i _ (fun i => q16 (q26.run i)) q31
                                                   (@Rep.reidx _ _ _ i q16 q17 q26) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q12 i) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                   (hval i) _ (fun i => (q16 (q26.run i)).val) (@Transfer.Prog.models_empty q26.stage) q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k j) _
                                                   (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q28 (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q7 q8 q15) q26)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _
                                                   (fun i => (q7 (q15.run (q26.run i))).val) (@Transfer.Prog.models_empty q26.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q36
                                                   (@Transfer.tr_std q26.stage ℕ 1) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval j) 1) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   ℕ) (fixed ℕ) _ (hval j + 1) _ (fun i => (q7 (q15.run (q26.run i))).val + 1) q34 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q42 := (fun
                                                   (q41 : ShelfModel.Sample) => q0 _ _ (q27 q41) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q40 q42) :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q25) q44 :) :);
                                                   (Transfer.discharge _ _ (Stop k) _ _ q14 q46 :) :); (Transfer.discharge _ _ (HFin k) _ _ q5 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :)
                                                 exact Transfer.doneClose _ _ q50); rename_i qc0; clear k qc0 left_dim i f m lf j h; intro k j i h); omega),
        min_eq_right (not_lt.mp h),sub_self,Sub.dim_bot]

variable {X}

/-- Prefix dimension profile of a cut (e.g., kernel). -/
def stock (U : (Stage X k).Sub) (i : Stop k) := (left X i ⊓ U).dim

theorem legal_stock : Legal (stock (X:=X) (k:=k)) := by unfold stock; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto (Stage X k) J_1)) (Plot.app (Plot.app (Plot.app
  (Sub.legal_inf J_1) (legal_auto (Stage X k) J_1)) (Plot.app (legal_left X J_1) a_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))

variable (U : (Stage X k).Sub)

theorem diagonal (i : Stop k) : band X i i = ⊥ := apart X i

theorem band_bound {i j : Stop k} (le : hval j ≤ hval i) :
    (band X j i ⊓ U).dim ≤ stock U i - stock U j := by
  let A := band X j i ⊓ U
  let B := left X j ⊓ U
  have e : A ⊓ B = ⊥ := bot_unique (by
    rw [←apart X j]
    exact le_inf (inf_le_right.trans inf_le_left)
      (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  rw [le_sub_iff_add_le, stock, stock]
  change A.dim + B.dim ≤ _
  rw [←Sub.dim_inf_add_sup, e, Sub.dim_bot,zero_add]
  exact Sub.dim_mono (sup_le (inf_le_inf inf_le_left le_rfl)
    (inf_le_inf (mono X le) le_rfl))

variable (X)

theorem band_last (j : Stop k) :
    (band X j (finalStop k)).dim = (Stage X k).dim - index G j * X.dim := by
  have h := Sub.dim_inf_add_sup (left X j) (right X j)
  rw [apart,cover,Sub.dim_bot,Sub.dim_top,left_dim] at h
  rw [band,full,top_inf_eq]; linarith only [h]

def key (j : HFin k) : X ⟶ₕ Stage X k := Hom.single (fun _ => X) j

theorem legal_key : Legal (key X (k:=k)) := by unfold key; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto (HFin k) J)) (plot_proof fun i => ‹Scale.Small G (HFin k)›)) (plot_fun
                                                 fun J_1 r x a => legal_auto X J_1)) a

theorem key_inj (j : HFin k) : (key X j).Injective := by
  intro _ _ _ h
  unfold key at h
  have z := congrArg (fun x => El.eval x j) h
  rwa [Hom.eval_single_self (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J),Hom.eval_single_self (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J)] at z

theorem band_key (i : Stop k) (j : HFin k) (e : hval i = hval j + 1) :
    band X (prev i) i ≤ (key X j).range := by
  rw [band,left,right,←(board X).cap (fun _ => mem_cap)]
  unfold board
  dsimp only
  rw [Sub.pi_eq_join (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J)
    (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const (cap (early i) (inv (early (prev i)))) J) a)) (legal_auto ⊤ J) (legal_auto ⊥ J))]
  refine Sub.join_le (hU := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto X J)) (legal_auto (pi fun j => X) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J)
                                 (legal_auto (HFin k) J)) (plot_proof fun i => ‹Scale.Small G (HFin k)›)) (plot_fun fun J_1 r x a => legal_auto X J_1)) a)) (plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const (cap (early i) (inv
    (early (prev i)))) J) a)) (legal_auto ⊤ J) (legal_auto ⊥ J))) ?_
  intro b
  split
  · next h =>
      have : b = j := by simp at h; (suffices q0 : ∀ {k : ℕ} (b : Fin k) (i : Fin (k + 1)), b.val < i.val ∧ i.val ≤ b.val + 1 → ∀ (j : Fin k), i.val = j.val + 1 → b = j from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        let q12 := k + 1
                                        have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q61 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                                          (q8 : Rep q6.stage b q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                          have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q6.stage ℕ 1) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@instAddHy._proof_1 ℕ instAddNat k 1) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q2 (q6.run i) + 1) (@Transfer.Prog.models_empty q6.stage) q11 :);
                                          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q60 := (fun (q15 : Reidx q6.stage) (q16 : (i : ShelfModel.Sample) → Fin (q2 (q6.run (q15.run i)) + 1))
                                          (q17 : Rep q15.stage i q16) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k b) _ (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _
                                          (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx q3 q6) q15)) (@Rep.reidx _ _ _ b q7 q8 q15)) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval b) _
                                          (fun i => (q7 (q15.run i)).val) (@Transfer.Prog.models_empty q15.stage) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _
                                          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx q3 q6) q15))
                                          (@Transfer.tr_std _ ℕ _)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q2 (q6.run (q15.run i)) + 1) (@Transfer.Prog.models_empty q15.stage) q20 :);
                                          have q22 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q12) _ i _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q12 i) _ q22 :);
                                          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q16 i).val) q19 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :);
                                          have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q16 i).val) (@Transfer.Prog.models_empty q15.stage) q23 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@instAddHy._proof_1 ℕ instAddNat (hval b) 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q19 (@Transfer.tr_std _ ℕ _)) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                          (hval b + 1) _ (fun i => (q7 (q15.run i)).val + 1) q26 q27 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q58 := (fun (q30 : Reidx q15.stage)
                                          (q31 : ∀ (i : ShelfModel.Sample), (q7 (q15.run (q30.run i))).val < (q16 (q30.run i)).val ∧ (q16 (q30.run i)).val ≤ (q7 (q15.run (q30.run i))).val + 1) => have q32 := (Transfer.Prog.models_push _
                                          (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q6.run (q15.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q15) q30) :);
                                          have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :); have q57 := (fun (q34 : Reidx q30.stage) (q35 : (i : ShelfModel.Sample) → Fin (q2 (q6.run (q15.run (q30.run (q34.run i))))))
                                          (q36 : Rep q34.stage j q35) => have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                                          (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q15) q30) q34)) (@Transfer.tr_std _ ℕ _)) :);
                                          have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q2 (q6.run (q15.run (q30.run (q34.run i)))) + 1) (@Transfer.Prog.models_empty q34.stage) q37 :);
                                          have q39 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q12) _ i _ (fun i => q16 (q30.run (q34.run i))) q38 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q16 q17 q30) q34) :);
                                          have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q12 i) _ q39 :); have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q15) q30) q34 :);
                                          have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q6.run (q15.run (q30.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q41 :);
                                          have q43 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin k) _ j _ q35 q42 q36 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k j) _ q43 :);
                                          have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q35 i).val) (@Transfer.Prog.models_empty q34.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                                          ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q45 (@Transfer.tr_std q34.stage ℕ 1) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval j) 1) _ q46 :); have q55 := (fun
                                          (q48 : Reidx q34.stage) (q49 : ∀ (i : ShelfModel.Sample), (q16 (q30.run (q34.run (q48.run i)))).val = (q35 (q48.run i)).val + 1) => have q50 := (Rep.reidx (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _
                                          (@Rep.reidx _ _ _ b q7 q8 q15) q30) q34) q48 :); have q51 := (Transfer.tr_eq _ _ _ _ _ _ q50 (@Rep.reidx _ _ _ j q35 q36 q48) :); have q53 := (fun (q52 : ShelfModel.Sample) => q0 _ _ (q31 (q34.run
                                          (q48.run q52))) _ (q49 q52) :); (Transfer.doneBase q48.stage _ (Transfer.finish _ _ q51 q53) :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_eq _ _ (hval i) _ _ _ q40 q47) q55 :) :);
                                          (Transfer.discharge _ _ (HFin k) _ _ q33 q57 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_and _ _ _ _ q25 q29) q58 :) :); (Transfer.discharge _ _ (Stop k) _ _ q14 q60 :) :);
                                          (Transfer.discharge _ _ (HFin k) _ _ q5 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q62 :)
                                        exact Transfer.doneClose _ _ q64); rename_i qc0; clear k qc0 band_key i j e b h; intro k b i h j e); omega
      subst b; exact le_rfl
  · simp

end Keys
end OAI.NumberTheory.EllipticRank.SAM
