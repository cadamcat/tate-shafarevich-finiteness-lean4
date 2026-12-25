-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Lead

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Convolution
open scoped Classical
open Hom

variable {I : NSA.Obj.{0}} [G.Small I]
variable {c : Clock G} {X Z : C.Obj}

private def fold (c : Clock G) (Z : C.Obj) : Stage Z c.N ⟶ₕ Z :=
  Hom.copi fun _ => Hom.id Z

private def cumulative (c : Clock G) (Z : C.Obj) :
    Stage Z c.N ⟶ₕ Stage Z c.N :=
  Hom.copi fun t => Hom.pi fun z => if hval t ≤ hval z then Hom.id Z else 0

private theorem cumulative_single (t p : c.Time) (ht : hval p = hval t + 1) :
    (cumulative c Z).comp (Hom.single (fun _ => Z) t) -
    (cumulative c Z).comp (Hom.single (fun _ => Z) p) = Hom.single (fun _ => Z) t := by
  ext x z
  simp only [cumulative]
  rw [copi_comp_single (hA := by exact fun I => plot_fun fun J r x a => legal_auto Z J) (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pi J) (legal_auto (HFin (Clock.N c)) J))
                                                                                                    (plot_proof fun i => Clock.small_Time c)) (legal_auto Z J)) (plot_fun fun J_1 r x a => legal_auto Z J_1)) (plot_fun fun J_1 r x_1 a =>
    plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
    (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
    (Clock.N c)) J_1) ‹Plot x_1›)))) (legal_auto (Hom.id Z) J_1) (legal_auto 0 J_1))),copi_comp_single (hA := by exact fun I => plot_fun fun J r x a => legal_auto Z J)
    (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pi J) (legal_auto (HFin (Clock.N c)) J)) (plot_proof fun i => Clock.small_Time c)) (legal_auto Z J)) (plot_fun fun J_1 r x a =>
                legal_auto Z J_1)) (plot_fun fun J_1 r x_1 a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
    (Clock.N c)) J_1) ‹Plot x_1›)))) (legal_auto (Hom.id Z) J_1) (legal_auto 0 J_1))),sub_apply,El.eval_sub,eval_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto Z J)
    (hf := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto
                (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (hval t)) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
                (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J) ‹Plot x›)))) (legal_auto (Hom.id Z) J) (legal_auto 0 J)),eval_pi
      (hA := by exact fun I => plot_fun fun J r x a => legal_auto Z J) (hf := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push
                                                                                   ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (hval p)) J) (Transfer.Prog.plot_read
                                                                                   ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
                                                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J) ‹Plot x›)))) (legal_auto (Hom.id Z) J)
                                                                                   (legal_auto 0 J)),eval_single]
  by_cases e : z = t
  · subst z
    have : ¬ hval p ≤ hval t := by (suffices q0 : ∀ (capture : ℕ), ∀ (x11 : Fin capture), ∀ (x12 : Fin capture), (@Eq ℕ x11.val (@HAdd.hAdd ℕ ℕ ℕ _ x12.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) → ¬x11.val ≤ x12.val from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.N c) q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2
                                         (q4.run i))) (q6 : Rep q4.stage p q5) => have q30 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) =>
                                         have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                         have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.N c)) _ p _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1
                                         (Clock.N c) p) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.N c)) _ t _ q8 q10 q9 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1
                                         (Clock.N c) t) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q8 i).val) (@Transfer.Prog.models_empty q7.stage) q14 :);
                                         have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q15 (@Transfer.tr_std q7.stage ℕ 1) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
                                         (@instAddHy._proof_1 ℕ instAddNat (hval t) 1) _ q16 :); have q28 := (fun (q18 : Reidx q7.stage) (q19 : ∀ (i : ShelfModel.Sample), (q5 (q7.run (q18.run i))).val = (q8 (q18.run i)).val + 1) =>
                                         have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                         (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q18)) (@Rep.reidx _ _ _ p _ (Rep.reidx q6 q7) q18)) :); have q21 := (Transfer.Prog.models_push _
                                         (fun ρ => ℕ) (fixed ℕ) _ (hval p) _ (fun i => (q5 (q7.run (q18.run i))).val) (@Transfer.Prog.models_empty q18.stage) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1
                                         (Clock.N c) t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
                                         (Rep.reidx q3 q4) q7) q18)) (@Rep.reidx _ _ _ t q8 q9 q18)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q8 (q18.run i)).val) q21 q22 :);
                                         have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q26 := (fun (q25 : ShelfModel.Sample) => q0 _ _ _ (q19 q25) :); have q27 := (Transfer.finish _ _
                                         (Transfer.tr_not _ _ q24) q26 :); (Transfer.doneBase q18.stage _ q27 :) :); (Transfer.dischargeProof _ _ _ ht _ (Transfer.tr_eq _ _ (hval p) _ _ _ q12 q17) q28 :) :); (Transfer.discharge _ _
                                         (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q30 :) :);
                                         (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q32 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
                                       exact Transfer.doneClose _ _ q36); clear t p ht; intro capture p t ht); omega
    simp [this]
  · have h : hval t ≤ hval z ↔ hval p ≤ hval z := by (suffices q0 : ∀ (capture : ℕ), ∀ (x13 : Fin capture), ∀ (x14 : Fin capture), (@Eq ℕ x13.val (@HAdd.hAdd ℕ ℕ ℕ _ x14.val (@OfNat.ofNat ℕ
                                                        (nat_lit 1) One.toOfNat1))) → ∀ (z : Fin capture), ¬z = x14 → (x14.val ≤ z.val ↔ x13.val ≤ z.val) from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.N c) q2) => have q49 := (fun (q4 : Reidx q1)
                                                           (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage p q5) => have q47 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i))))
                                                           (q9 : Rep q7.stage t q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage)
                                                           (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.N c)) _ p _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
                                                           have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) p) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin
                                                           (Clock.N c)) _ t _ q8 q10 q9 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) t) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                           (fixed ℕ) _ (hval t) _ (fun i => (q8 i).val) (@Transfer.Prog.models_empty q7.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q15
                                                           (@Transfer.tr_std q7.stage ℕ 1) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval t) 1) _ q16 :); have q45 := (fun (q18 : Reidx q7.stage)
                                                           (q19 : ∀ (i : ShelfModel.Sample), (q5 (q7.run (q18.run i))).val = (q8 (q18.run i)).val + 1) => have q43 := (fun (q20 : Reidx q18.stage) (q21 : (i : ShelfModel.Sample) → Fin (q2
                                                           (q4.run (q7.run (q18.run (q20.run i)))))) (q22 : Rep q20.stage z q21) => have q23 := (Transfer.tr_not _ _ (@Transfer.tr_eq _ _ _ z t q21 _ q22 (@Rep.reidx _ _ _ t _
                                                           (@Rep.reidx _ _ _ t q8 q9 q18) q20)) :); have q42 := (fun (q24 : Reidx q20.stage) (q25 : ∀ (i : ShelfModel.Sample), ¬q21 (q24.run i) = q8 (q18.run (q20.run (q24.run i)))) =>
                                                           have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q4.run (q7.run (q18.run (q20.run (q24.run i))))))
                                                           (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q18) q20) q24) :);
                                                           have q27 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.N c)) _ t _ (fun i => q8 (q18.run (q20.run (q24.run i)))) q26 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _
                                                           (@Rep.reidx _ _ _ t q8 q9 q18) q20) q24) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) t) _ q27 :); have q29 := (Transfer.Prog.models_push _
                                                           (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q8 (q18.run (q20.run (q24.run i)))).val) (@Transfer.Prog.models_empty q24.stage) q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (@hval._proof_1 (Clock.N c) z) _ (@Transfer.Prog.models_push _ _ _ _ _ z _ _ q26 (@Rep.reidx _ _ _ z q21 q22 q24)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                           (fixed ℕ) _ (hval z) _ (fun i => (q21 (q24.run i)).val) q29 q30 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :);
                                                           have q33 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.N c)) _ p _ (fun i => q5 (q7.run (q18.run (q20.run (q24.run i))))) q26 (@Rep.reidx _ _ _ p _
                                                           (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx q6 q7) q18) q20) q24) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) p) _ q33 :);
                                                           have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval p) _ (fun i => (q5 (q7.run (q18.run (q20.run (q24.run i))))).val)
                                                           (@Transfer.Prog.models_empty q24.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval z) _ (fun i => (q21 (q24.run i)).val) q35 q30 :);
                                                           have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q40 := (fun (q38 : ShelfModel.Sample) => q0 _ _ _ (q19 (q20.run (q24.run q38))) _ (q25 q38) :);
                                                           have q41 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q32 q37) q40 :); (Transfer.doneBase q24.stage _ q41 :) :); (Transfer.dischargeProof _ _ _ e _ q23 q42 :) :);
                                                           (Transfer.discharge _ _ (HFin (Clock.N c)) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                                                           (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q18))) q43 :) :); (Transfer.dischargeProof _ _ _ ht _ (Transfer.tr_eq _ _ (hval p) _ _ _ q12 q17) q45 :) :);
                                                           (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                                                           (@Rep.reidx q1 _ _ _ q2 q3 q4))) q47 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                           (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q51 :)
                                                         exact Transfer.doneClose _ _ q53); clear t p ht z e; intro capture p t ht z e); omega
    simp [h,e]

namespace Good
variable {d : I → ℕˢ} {f : I → (X ⟶ₕ Z)}
variable {u : Beat c X} {v : Beat c Z} (h : Good c d f u v)
include h

private theorem folded (t : c.Lane) :
    (fold c Z).comp (ray c d f t) = ∑ₕ i, f i := by
  have ld := h.ld
  have lf := h.lf
  rw [ray, comp_sum (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Z J)) (legal_auto (Obj.pi fun j => Z) J)) (Plot.app (Plot.app (Plot.app
                                (Plot.app (legal_single J) (legal_auto (Clock.Time c) J)) (plot_proof fun i => Clock.small_Time c)) (plot_fun fun J_1 r x a => legal_auto Z J_1)) (Plot.app (Clock.legal_encode c J) (Transfer.Prog.plot_read
                                ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                (fixed ℕ) Transfer.Prog.empty (hval t)) J) (Plot.app (ld J) a)))))) (Plot.app (lf J) a))]
  apply Hom.sum_congr; intro
  rw [← Hom.comp_assoc, fold,copi_comp_single (hA := by exact fun I => plot_fun fun J r x a => legal_auto Z J) (hf := by exact fun I => plot_fun fun J r x a => legal_auto (Hom.id Z) J),id_comp]

private theorem recovered (t p : c.Lane) (ht : hval p = hval t + 1) :
    (cumulative c Z).comp (ray c d f t) - (cumulative c Z).comp (ray c d f p) =
      ray c d f t := by
  have ld := h.ld
  have lf := h.lf
  unfold ray
  rw [comp_sum (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Z J)) (legal_auto (Obj.pi fun j => Z) J)) (Plot.app (Plot.app (Plot.app
                           (Plot.app (legal_single J) (legal_auto (Clock.Time c) J)) (plot_proof fun i => Clock.small_Time c)) (plot_fun fun J_1 r x a => legal_auto Z J_1)) (Plot.app (Clock.legal_encode c J) (Transfer.Prog.plot_read
                           ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                           (hval t)) J) (Plot.app (ld J) a)))))) (Plot.app (lf J) a)),comp_sum
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Z J)) (legal_auto (Obj.pi fun j => Z) J)) (Plot.app (Plot.app (Plot.app (Plot.app
                (legal_single J) (legal_auto (Clock.Time c) J)) (plot_proof fun i => Clock.small_Time c)) (plot_fun fun J_1 r x a => legal_auto Z J_1)) (Plot.app (Clock.legal_encode c J) (Transfer.Prog.plot_read
                ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                (hval p)) J) (Plot.app (ld J) a)))))) (Plot.app (lf J) a)),←Hom.sum_sub (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto
                                                                                                    (Stage Z (Clock.N c)) J)) (legal_auto (Stage Z (Clock.N c)) J)) (legal_auto (cumulative c Z) J)) (Plot.app (Plot.app (Plot.app (Plot.app
    (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Z J)) (legal_auto (Πₕ (j : NSA.Obj.El (Clock.Time c)), Z) J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_single J) (legal_auto (Clock.Time c) J)) (plot_proof fun i =>
    Clock.small_Time c)) (plot_fun fun J_1 r x a => legal_auto Z J_1)) (Plot.app (Clock.legal_encode c J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (hval t)) J) (Plot.app (ld J) ‹Plot x›)))))) (Plot.app (lf J) ‹Plot x›)))
    (hg := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto (Stage Z (Clock.N c)) J)) (legal_auto (Stage Z (Clock.N c)) J)) (legal_auto
                (cumulative c Z) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Z J)) (legal_auto (Πₕ (j : NSA.Obj.El (Clock.Time c)), Z) J)) (Plot.app (Plot.app (Plot.app (Plot.app
    (legal_single J) (legal_auto (Clock.Time c) J)) (plot_proof fun i => Clock.small_Time c)) (plot_fun fun J_1 r x a => legal_auto Z J_1)) (Plot.app (Clock.legal_encode c J) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (hval p)) J) (Plot.app
      (ld J) ‹Plot x›)))))) (Plot.app (lf J) ‹Plot x›)))]
  apply Hom.sum_congr; intro i
  have e : hval (c.encode (hval p + d i)) = hval (c.encode (hval t + d i)) + 1 := by
    rw [c.val_encode (c.lane_bound _ (h.bound i)),c.val_encode (c.lane_bound _ (h.bound i))]
    (suffices q0 : ∀ (capture : ℕ), ∀ (x21 : Fin capture), ∀ (x22 : Fin capture), (@Eq ℕ x21.val (@HAdd.hAdd ℕ ℕ ℕ _ x22.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) → ∀ (x24 : ℕ), @Eq ℕ (x21.val + x24) (@HAdd.hAdd ℕ ℕ ℕ _
       (x22.val + x24) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q26 := @instAddHy._proof_1 ℕ instAddNat (hval t + d i) 1
        have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.T c) q2) => have q43 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
          (q6 : Rep q4.stage p q5) => have q41 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (Clock.T c) _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ p _ (fun i => q5
          (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) p) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ t _ q8 q10 q9 :);
          have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) t) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q8 i).val)
          (@Transfer.Prog.models_empty q7.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q15 (@Transfer.tr_std q7.stage ℕ 1) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat (hval t) 1) _ q16 :); have q39 := (fun (q18 : Reidx q7.stage) (q19 : ∀ (i : ShelfModel.Sample), (q5 (q7.run (q18.run i))).val = (q8 (q18.run i)).val + 1) =>
          have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage)
          (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q18)) (@Rep.reidx _ _ _ p _ (Rep.reidx q6 q7) q18)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval p) _ (fun i => (q5 (q7.run (q18.run i))).val)
          (@Transfer.Prog.models_empty q18.stage) q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q18)) (@Rep.reidx _ _ _ t q8 q9 q18)) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q8
          (q18.run i)).val) (@Transfer.Prog.models_empty q18.stage) q27 :); have q37 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q18.stage (d i) q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (d i) _ q20 q23 q21 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval p) (d i)) _ q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (d i) _ q20 q28 q21 :);
          have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval t) (d i)) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t + d i) _ (fun i => (q8 (q18.run i)).val + q20 i)
          (@Transfer.Prog.models_empty q18.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q31 (@Transfer.tr_std q18.stage ℕ 1) :); have q33 := (Transfer.tr_eq _ _ _ _ _ _ q25
          (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q32) :); have q35 := (fun (q34 : ShelfModel.Sample) => q0 _ _ _ (q19 q34) (q20 q34) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q33 q35) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q18.stage Type ℕ) q37 :) :); (Transfer.dischargeProof _ _ _ ht _ (Transfer.tr_eq _ _ (hval p) _ _ _ q12 q17) q39 :) :); (Transfer.discharge _ _ (Clock.Lane c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q41 :) :); (Transfer.discharge _ _ (Clock.Lane c) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q45 :)
        exact Transfer.doneClose _ _ q47); clear t p ht; intro capture p t ht capture); omega
  ext x : 1
  simp only [sub_apply,comp_apply]
  simpa only [sub_apply,comp_apply] using Hom.congr (cumulative_single _ _ e) (f i x)

/-- Rank growth per additional input time: at least rank under
augmentation (sum of taps). That amount is visible summing outputs; on
adjacent-difference inputs output sum vanishes but recover previous rank. -/
theorem augment (U : X.Sub) :
    G.res c.T * (((∑ₕ i, f i).image U).dim) ≤
      ((conv c d f).image (Sub.pi fun _ => U)).dim := by
  have ld := h.ld
  have lf := h.lf
  let R := ray c d f
  let J (m : ℕˢ) := ⋁ₕ t : c.Lane, if hval t < m then (R t).image U else ⊥
  have lR : Legal R := ((legal_ray c).app ld).app lf
  have lJ : Legal J := by unfold J; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_join J) (legal_auto (Clock.Lane c) J)) (plot_proof fun i => Clock.instSmallHFinT c)) (legal_auto (Stage Z
                            (Clock.N c)) J)) (plot_fun fun J_1 r x_1 a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.T c)) J_1) ‹Plot x_1›))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app
    (Plot.app (Plot.app (Plot.app (legal_image J_1) (legal_auto X J_1)) (legal_auto (Stage Z (Clock.N c)) J_1)) (Plot.app (lR J_1) ‹Plot x_1›)) (legal_auto U J_1)) (legal_auto ⊥ J_1))
  let z := ((∑ₕ i, f i).image U).dim

  have pref (m) (t : c.Lane) (ht : hval t < m) : (R t).image U ≤ J m := by
    simpa only [if_pos ht] using Sub.le_join
      (fun t : c.Lane => if hval t < m then (R t).image U else ⊥) t

  have step (m) (hm : m < c.T) : z ≤ (J (m+1)).dim - (J m).dim := by
    have a : z ≤ ((fold c Z).image (J (m+1))).dim := by
      obtain ⟨t,ht⟩ : ∃ t : c.Lane, hval t < m+1 := by
        (suffices q0 : ∀ (x25 : ℕ), ∀ (capture : ℕ), (x25 < capture) → @Exists (Fin capture) (fun (t : Fin capture) => @LT.lt ℕ _ t.val (@HAdd.hAdd ℕ ℕ ℕ _ x25 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
            set_option backward.isDefEq.respectTransparency false in
            have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
              have q30 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (Clock.T c) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.T c) _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
              ρ.1.2 < ρ.2) _ _ q7 :); have q29 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q24 := (fun (q11 : NSA.Obj.El (Clock.Lane c)) (q12 : Reidx q9.stage)
              (q13 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q12.run i)))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.T c) _ (fun i => q4 (q9.run (q12.run i)))
              (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q5 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ q11 _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
              (@hval._proof_1 (Clock.T c) q11) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q11) _ (fun i => (q13 i).val) (@Transfer.Prog.models_empty q12.stage) q17 :);
              have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q20 := (Transfer.Prog.models_push _
              (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q12.stage ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m 1) _ q20 :); have q22 := (Transfer.Prog.models_push _
              (fun ρ => ℕ) (fixed ℕ) _ (m + 1) _ (fun i => q2 (q9.run (q12.run i)) + 1) q18 q21 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q22 :) :); have q25 := (@Transfer.tr_ex q9.stage (Clock.Lane c) (fun i => Fin (q4
              (q9.run i))) (fun t => hval t < m + 1) (fun i t => t.val < q2 (q9.run i) + 1) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
              (@Rep.reidx q1 _ _ _ q4 q5 q9))) q24 :); have q27 := (fun (q26 : ShelfModel.Sample) => q0 _ _ (q10 q26) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q25 q27) :) :); (Transfer.dischargeProof _ _ _ hm _ q8 q29 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :)
            exact Transfer.doneClose _ _ q34); clear m hm; intro m capture hm); exact ⟨⟨m,hm⟩,by simp⟩
      rw [show z = ((((fold c Z).comp (R t)).image U)).dim by rw [h.folded]]
      rw [image_comp]; exact Sub.dim_mono (image_mono _ (pref _ _ ht))
    have b : J m ≤ (cumulative c Z).image (J (m+1) ⊓ (fold c Z).ker) := by
      refine Sub.join_le (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                                     (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                                     ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.T c)) J) ‹Plot x›))) (legal_auto m J))) (Plot.app (Plot.app (Plot.app
                                     (Plot.app (legal_image J) (legal_auto X J)) (legal_auto (Stage Z (Clock.N c)) J)) (Plot.app (lR J) ‹Plot x›)) (legal_auto U J)) (legal_auto ⊥ J)) ?_
      intro t; split
      · next ht =>
        obtain ⟨p,hp⟩ : ∃ p : c.Lane, hval p = hval t + 1 := by
          (suffices q0 : ∀ (capture : ℕ), ∀ (x29 : Fin capture), ∀ (x30 : ℕ), (x29.val < x30) → (x30 < capture) → @Exists (Fin capture) (fun (p : Fin capture) => @Eq ℕ p.val (@HAdd.hAdd ℕ ℕ ℕ _ x29.val (@OfNat.ofNat ℕ
             (nat_lit 1) One.toOfNat1))) from (by
              set_option backward.isDefEq.respectTransparency false in
              have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.T c) q2) => have q44 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                (q6 : Rep q4.stage t q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.T c) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ t _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) t) _ q10 :);
                have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q11 :); have q42 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q4.stage m q7) =>
                have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q7 q12 q8 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q41 := (fun (q15 : Reidx q4.stage)
                (q16 : ∀ (i : ShelfModel.Sample), (q5 (q15.run i)).val < q7 (q15.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q7 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                (Rep.reidx q8 q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.T c) _ (fun i => q2 (q4.run (q15.run i))) q17 (Rep.reidx (Rep.reidx q3 q4) q15) :); have q19 := (Transfer.Prog.tr_readProp _
                (fun ρ => ρ.1.2 < ρ.2) _ _ q18 :); have q40 := (fun (q20 : Reidx q15.stage) (q21 : ∀ (i : ShelfModel.Sample), q7 (q15.run (q20.run i)) < q2 (q4.run (q15.run (q20.run i)))) => have q35 := (fun (q22 : NSA.Obj.El
                (Clock.Lane c)) (q23 : Reidx q20.stage) (q24 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q15.run (q20.run (q23.run i)))))) (q25 : Rep q23.stage q22 q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
                (Rep.reidx q3 q4) q15) q20) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.T c) _ (fun i => q2 (q4.run (q15.run (q20.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :);
                have q28 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ q22 _ q24 q27 q25 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) q22) _ q28 :);
                have q30 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ t _ (fun i => q5 (q15.run (q20.run (q23.run i)))) q27 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q5 q6 q15) q20) q23) :);
                have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) t) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q5 (q15.run (q20.run (q23.run i)))).val)
                (@Transfer.Prog.models_empty q23.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q32 (@Transfer.tr_std q23.stage ℕ 1) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
                (@instAddHy._proof_1 ℕ instAddNat (hval t) 1) _ q33 :); (Transfer.tr_eq _ _ (hval q22) _ _ _ q29 q34 :) :); have q36 := (@Transfer.tr_ex q20.stage (Clock.Lane c) (fun i => Fin (q2 (q4.run (q15.run (q20.run i))))) (fun p =>
                hval p = hval t + 1) (fun i p => p.val = (q5 (q15.run (q20.run i))).val + 1) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _
                (Rep.reidx (Rep.reidx q3 q4) q15) q20))) q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => q0 _ _ _ (q16 (q20.run q37)) (q21 q37) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q36 q38) :) :);
                (Transfer.dischargeProof _ _ _ hm _ q19 q40 :) :); (Transfer.dischargeProof _ _ _ ht _ q14 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q42 :) :); (Transfer.discharge _ _
                (Clock.Lane c) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q44 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :)
              exact Transfer.doneClose _ _ q48); clear m hm a t ht; intro capture t m ht hm); exact ⟨⟨_,by omega⟩,rfl⟩
        have t' : hval t < m+1 := by (suffices q0 : ∀ (capture : ℕ), ∀ (x31 : Fin capture), ∀ (x32 : ℕ), (x31.val < x32) → @LT.lt ℕ _ x31.val (@HAdd.hAdd ℕ ℕ ℕ _ x32 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.T c) q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2
                                           (q4.run i))) (q6 : Rep q4.stage t q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.T c) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                           (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ t _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1
                                           (Clock.T c) t) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q11 :); have q28 := (fun
                                           (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q4.stage m q7) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q7 q12 q8 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                           ρ.1.2 < ρ.2) _ _ q13 :); have q27 := (fun (q15 : Reidx q4.stage) (q16 : ∀ (i : ShelfModel.Sample), (q5 (q15.run i)).val < q7 (q15.run i)) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@hval._proof_1 (Clock.T c) t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ _ _
                                           (Rep.reidx q3 q4) q15)) (@Rep.reidx _ _ _ t q5 q6 q15)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q5 (q15.run i)).val)
                                           (@Transfer.Prog.models_empty q15.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q7 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                           (Rep.reidx q8 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q15.stage ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@instAddHy._proof_1 ℕ instAddNat m 1) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m + 1) _ (fun i => q7 (q15.run i) + 1) q18 q21 :);
                                           have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q22 :); have q25 := (fun (q24 : ShelfModel.Sample) => q0 _ _ _ (q16 q24) :); (Transfer.doneBase q15.stage _
                                           (Transfer.finish _ _ q23 q25) :) :); (Transfer.dischargeProof _ _ _ ht _ q14 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q28 :) :); (Transfer.discharge _ _
                                           (Clock.Lane c) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q30 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :)
                                         exact Transfer.doneClose _ _ q34); clear m hm a t ht hp; intro capture t m ht); omega
        have p' : hval p < m+1 := by (suffices q0 : ∀ (capture : ℕ), ∀ (x32 : Fin capture), ∀ (x33 : Fin capture), (@Eq ℕ x32.val (@HAdd.hAdd ℕ ℕ ℕ _ x33.val (@OfNat.ofNat ℕ
                                        (nat_lit 1) One.toOfNat1))) → ∀ (x35 : ℕ), (x33.val < x35) → @LT.lt ℕ _ x32.val (@HAdd.hAdd ℕ ℕ ℕ _ x35 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.T c) q2) => have q48 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2
                                           (q4.run i))) (q6 : Rep q4.stage p q5) => have q46 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) =>
                                           have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.T c) _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                           have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ p _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1
                                           (Clock.T c) p) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ t _ q8 q10 q9 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1
                                           (Clock.T c) t) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q8 i).val) (@Transfer.Prog.models_empty q7.stage) q14 :);
                                           have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q15 (@Transfer.tr_std q7.stage ℕ 1) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@instAddHy._proof_1 ℕ instAddNat (hval t) 1) _ q16 :); have q44 := (fun (q18 : Reidx q7.stage) (q19 : ∀ (i : ShelfModel.Sample), (q5 (q7.run (q18.run i))).val = (q8 (q18.run i)).val + 1) =>
                                           have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                           (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q18)) (@Rep.reidx _ _ _ t q8 q9 q18)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                           (fixed ℕ) _ (hval t) _ (fun i => (q8 (q18.run i)).val) (@Transfer.Prog.models_empty q18.stage) q22 :); have q42 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q18.stage m q20) =>
                                           have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q20 q23 q21 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :); have q41 := (fun
                                           (q26 : Reidx q18.stage) (q27 : ∀ (i : ShelfModel.Sample), (q8 (q18.run (q26.run i))).val < q20 (q26.run i)) => have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q18) q26 :);
                                           have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.T c) _ (fun i => q2 (q4.run (q7.run (q18.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q28 :);
                                           have q30 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ p _ (fun i => q5 (q7.run (q18.run (q26.run i)))) q29 (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q18) q26) :);
                                           have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) p) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval p) _ (fun i => (q5 (q7.run (q18.run
                                           (q26.run i)))).val) (@Transfer.Prog.models_empty q26.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q20 (q26.run i))
                                           (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q21 q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q33 (@Transfer.tr_std q26.stage ℕ 1) :);
                                           have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m 1) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m + 1) _ (fun i => q20
                                           (q26.run i) + 1) q32 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q36 :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 _ _ _ (q19 (q26.run q38)) _ (q27 q38) :);
                                           (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q37 q39) :) :); (Transfer.dischargeProof _ _ _ ht _ q25 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q18.stage Type ℕ) q42 :) :); (Transfer.dischargeProof _ _ _ hp _ (Transfer.tr_eq _ _ (hval p) _ _ _ q12 q17) q44 :) :); (Transfer.discharge _ _ (Clock.Lane c) _ _
                                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q46 :) :); (Transfer.discharge _ _
                                           (Clock.Lane c) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q48 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :)
                                         exact Transfer.doneClose _ _ q52); clear m hm a t ht p hp t'; intro capture p t hp m ht); omega
        intro s y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        refine mem_image.mpr ⟨R t x - R p x, ?_, ?_⟩

        · rw [Sub.mem_inf,mem_ker]
          refine ⟨Sub.sub_mem _ (pref _ _ t' (mem_image_of_mem _ hx))
            (pref _ _ p' (mem_image_of_mem _ hx)), ?_⟩
          rw [apply_sub, ← comp_apply, ← comp_apply, h.folded,h.folded,sub_self]
        · rw [apply_sub, ← comp_apply, ← comp_apply, ← Hom.sub_apply,h.recovered t p hp]
      · exact bot_le
    have c' := (Sub.dim_mono b).trans (dim_image_le ..)
    linarith only [a,c',(fold c Z).dim_inf_ker_add_image (J (m+1))]

  rw [h.conv_image]
  have start := (J 0).dim_nonneg
  calc
    _ = Scale.sum fun _ : HFin c.T => z := by rw [Scale.sum_const,hcard_hFin]
    _ ≤ Scale.sum fun t : HFin c.T => (J (hval t+1)).dim - (J (hval t)).dim :=
      Scale.sum_mono (by exact fun I => plot_fun fun J r x a => legal_auto z J) (by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto (Stage Z
                                                                                      (Clock.N c)) J_1)) (Plot.app (lJ J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2)
                                                                                      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1)
                                                                                      (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
                                                                                      Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.T c)) J_1) ‹Plot x›))) (legal_auto 1 J_1))))))
                                                                                      (Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto (Stage Z (Clock.N c)) J_1)) (Plot.app (lJ J_1) (Transfer.Prog.plot_read
        ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
        (Clock.T c)) J_1) ‹Plot x›))))) fun t =>
                                                    step (hval t) (by (suffices q0 : ∀ (capture : ℕ) (t : Fin capture), t.val < capture from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.T c) q2) => have q16 := (fun (q4 : Reidx q1)
                                                                            (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage t q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.T c) _
                                                                            (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin
                                                                            (Clock.T c)) _ t _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) t) _ q8 :); have q10 := (Transfer.Prog.models_push _
                                                                            (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ (Clock.T c) _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :);
                                                                            have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2 (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :);
                                                                            (Transfer.discharge _ _ (HFin (Clock.T c)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                                                                            (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                                                          exact Transfer.doneClose _ _ q20); clear t; intro capture t); exact t.isLt)
    _ = (J c.T).dim - (J 0).dim := Legal.sum_step (f:=fun i => (J i).dim) (by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto (Stage Z (Clock.N c)) J_1)) (Plot.app (lJ J_1) ‹Plot x›)) _
    _ ≤ _ := (sub_le_self _ start).trans (Sub.dim_mono (Sub.join_mono (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.T c)) J) ‹Plot x›))) (legal_auto (Clock.T c) J))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto X J)) (legal_auto (Stage Z (Clock.N c)) J)) (Plot.app (lR J) ‹Plot x›)) (legal_auto U J)) (legal_auto ⊥ J)) (by intro t; split; exact le_rfl; exact bot_le)))

end Good
end Convolution
end OAI.NumberTheory.EllipticRank.SAM
