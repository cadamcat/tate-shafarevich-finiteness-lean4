-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Shield.API
public import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.RankCircuits.HX.Meet

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {X : C.Obj}

lemma ker_rank {Y : C.Obj} (f : X ⟶ₕ Y) : f.ker.dim + f.rank = X.dim := by
  simpa only [top_inf_eq, Obj.Sub.dim_top, Hom.rank, Hom.range] using f.dim_inf_ker_add_image ⊤

lemma mem_pi_ker {I : NSA.Obj.{0}} [G.Small I] {Y : I → C.Obj}
    {f : ∀ i, X ⟶ₕ Y i} {x : X.El ⊤}
    (hY : Legal Y) (hf : Legal f) :
    x ∈ₕ (Hom.pi f).ker ↔ ∀ i, f i x = 0 := by
  rw [Hom.mem_ker]
  refine ⟨fun e i => ?_, fun h => HX.Obj.El.pi_ext (fun i => ?_)⟩
  · rw [← Hom.eval_pi (hA := by exact fun I => hY I) (hf := by exact fun I => hf I), e, HX.Obj.El.eval_zero]
  · rw [Hom.eval_pi (hA := by exact fun I => hY I) (hf := by exact fun I => hf I), h, HX.Obj.El.eval_zero]

variable {n : ℕˢ} [G.Small (HFin n)] {Y : HFin n → C.Obj}
variable (f : ∀ i, X ⟶ₕ Y i)

def past (k : ℕˢ) : X.Sub :=
  ⋀ₕ i, (if hval i < k then (f i).ker else ⊤)

variable {f} (hY : Legal Y) (hf : Legal f)

include hY hf

lemma mem_past {x : X.El ⊤} {k : ℕˢ} :
    x ∈ₕ past f k ↔ ∀ i, hval i < k → f i x = 0 := by
  rw [past, Obj.Sub.mem_meet (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                                         (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                                         ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) (legal_auto k J))) (Plot.app (Plot.app (Plot.app
                                         (Hom.legal_ker J) (legal_auto X J)) (Plot.app (hY J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)) (legal_auto ⊤ J))]
  refine forall_congr' fun i => ?_
  split <;> simp [*]

lemma rank_pi :
    (Hom.pi f).rank = Scale.sum (fun i => ((f i).image (past f (hval i))).dim) := by
  have zero : past f 0 = ⊤ := by
    ext
    rw [mem_past hY hf]
    simp [show ∀ k : ℕˢ, ¬k < 0 by (suffices q0 : ∀ (k : ℕ), @Not (@LT.lt ℕ _ k (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q8 := fun (q1 : NSA.Obj.El (fixed ℕ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℕ) (q4 : Rep q2.stage q1 q3) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                         (fixed ℕ) _ q1 _ q3 (@Transfer.Prog.models_empty q2.stage) q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q5 (@Transfer.tr_std q2.stage ℕ 0) :);
                                         have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); (Transfer.tr_not _ _ q7 :)
                                       have q9 := @Transfer.tr_all ShelfModel.Stage.first (fixed ℕ) (fun i => ℕ) (fun k => ¬k < 0) (fun i k => ¬k < 0) (@Transfer.tr_std ShelfModel.Stage.first Type ℕ) q8
                                       exact Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0))); omega]
  have last : past f n = (Hom.pi f).ker := by
    ext
    rw [mem_past hY hf, mem_pi_ker (hY := by exact fun I => hY I) (hf := by exact fun I => hf I)]
    simp [show ∀ i : HFin n, hval i < n by (suffices q0 : ∀ {n : ℕ} (i : Fin n), i.val < n from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q16 := (fun (q6 : NSA.Obj.El (HFin n)) (q7 : Reidx q1)
                                                 (q8 : (i : ShelfModel.Sample) → Fin (q2 (q7.run i))) (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run i))
                                                 (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q6 _ q8 q10 q9 :);
                                                 have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n q6) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q6) _ (fun i => (q8 i).val)
                                                 (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run i)) q13 (Rep.reidx q3 q7) :);
                                                 (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :) :); have q17 := (@Transfer.tr_all q1 (HFin n) (fun i => Fin (q2 i)) (fun i => hval i < n) (fun i i_1 =>
                                                 i_1.val < q2 i) q5 q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => @q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
                                               exact Transfer.doneClose _ _ q22); rename_i qc1 _; clear n qc1 Y f hY hf rank_pi zero; intro n); intro i; exact i.isLt]
  have step (i : HFin n) : past f (hval i + 1) = past f (hval i) ⊓ (f i).ker := by
    ext
    rw [Obj.Sub.mem_inf, mem_past hY hf, mem_past hY hf, Hom.mem_ker]
    simp [show ∀ j : HFin n, hval j < hval i + 1 ↔ hval j < hval i ∨ j = i by
      (suffices q0 : ∀ {x15 : ℕ}, ∀ (x16 : Fin x15), ∀ (j : Fin x15), @Iff (@LT.lt ℕ _ j.val (@HAdd.hAdd ℕ ℕ ℕ _ x16.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (j.val < x16.val ∨ j = x16) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q34 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q29 := (fun (q11 : NSA.Obj.El
            (HFin n)) (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Fin (q2 (q6.run (q12.run i)))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run
            (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q6) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q11 _ q13 q15 q14 :);
            have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n q11) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q11) _ (fun i => (q13 i).val) (@Transfer.Prog.models_empty q12.stage) q17 :);
            have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q15 (@Rep.reidx _ _ _ i q7 q8 q12)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
            (hval i) _ (fun i => (q7 (q12.run i)).val) (@Transfer.Prog.models_empty q12.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q20 (@Transfer.tr_std q12.stage ℕ 1) :);
            have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (q7
            (q12.run i)).val + 1) q18 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q23 :); have q25 := (Transfer.tr_eq _ _ _ _ _ _ q14 (Rep.reidx q8 q12) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
            ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 (q12.run i)).val) q18 q19 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :); (Transfer.tr_iff _ _ _ _ q24 (Transfer.tr_or _ _ _ _ q27 q25) :) :);
            have q30 := (@Transfer.tr_all q6.stage (HFin n) (fun i => Fin (q2 (q6.run i))) (fun j => hval j < hval i + 1 ↔ hval j < hval i ∨ j = i) (fun i j => j.val < (q7 i).val + 1 ↔ j.val < (q7 i).val ∨ j = q7 i) q10 q29 :);
            have q32 := (fun (q31 : ShelfModel.Sample) => @q0 (q2 (q6.run q31)) (q7 q31) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q30 q32) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q34 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
          exact Transfer.doneClose _ _ q37); rename_i qc1 _; clear n qc1 Y f hY hf rank_pi zero last i; intro n i); intro j; omega, or_imp, forall_and]
  have tel := Legal.sum_step (f := fun k => -(past f k).dim) (by unfold past; exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app (Plot.app (Obj.Sub.legal_dim J) (legal_auto X J)) (Plot.app (Plot.app (Plot.app
    (Plot.app (Obj.Sub.legal_meet J) (legal_auto (HFin n) J)) (plot_proof fun i => ‹Scale.Small G (HFin n)›)) (legal_auto X J)) (plot_fun fun J_1 r x_1 a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
    ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
    (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_1) ‹Plot x_1›))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
    (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker J_1) (legal_auto X J_1)) (Plot.app (hY J_1) ‹Plot x_1›)) (Plot.app (hf J_1) ‹Plot x_1›)) (legal_auto ⊤ J_1))))) n
  rw [zero,last,Obj.Sub.dim_top] at tel
  rw [show (Hom.pi f).rank = - (Hom.pi f).ker.dim - -X.dim by
    linarith only [ker_rank (Hom.pi f)], ← tel]
  congr 1; funext i
  rw [step]
  linarith only [(f i).dim_inf_ker_add_image (past f (hval i))]

lemma rank_pi_le :
    (Hom.pi f).rank ≤ Scale.sum (fun i => (f i).rank) := by
  rw [rank_pi hY hf]
  exact Scale.sum_mono (by unfold past; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Obj.Sub.legal_dim J) (Plot.app (hY J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto X J)) (Plot.app
    (hY J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_meet J) (legal_auto (HFin n) J)) (plot_proof fun i => ‹Scale.Small G (HFin n)›)) (legal_auto X J)) (plot_fun fun J_1 r x_1 a =>
    plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
    (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_1) ‹Plot x_1›))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
    (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (Plot.app (Plot.app (Plot.app
    (Hom.legal_ker J_1) (legal_auto X J_1)) (Plot.app (hY J_1) ‹Plot x_1›)) (Plot.app (hf J_1) ‹Plot x_1›)) (legal_auto ⊤ J_1)))))
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Hom.legal_rank J) (legal_auto X J)) (Plot.app (hY J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)) fun i =>
    Obj.Sub.dim_mono (Hom.image_le_range ..)

lemma le_rank_pi {m : HFin n → X.End} (hm : Legal m)
    (h : ∀ i j, hval i < hval j → (f i).comp (m j) = 0) :
    Scale.sum (fun i => ((f i).comp (m i)).rank) ≤ (Hom.pi f).rank := by
  rw [rank_pi hY hf]
  refine Scale.sum_mono (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Hom.legal_rank J) (legal_auto X J)) (Plot.app (hY J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J)
    (legal_auto X J)) (legal_auto X J)) (Plot.app (hY J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)) (Plot.app (hm J) ‹Plot x›)))
    (by unfold past; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Obj.Sub.legal_dim J) (Plot.app (hY J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto X J)) (Plot.app (hY J) ‹Plot x›))
    (Plot.app (hf J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_meet J) (legal_auto (HFin n) J)) (plot_proof fun i => ‹Scale.Small G (HFin n)›)) (legal_auto X J)) (plot_fun fun J_1 r x_1 a => plot_ite
    (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1)
    (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty n) J_1) ‹Plot x_1›))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker J_1)
    (legal_auto X J_1)) (Plot.app (hY J_1) ‹Plot x_1›)) (Plot.app (hf J_1) ‹Plot x_1›)) (legal_auto ⊤ J_1))))) fun i => Obj.Sub.dim_mono ?_
  unfold Hom.range
  rw [Hom.image_comp]
  apply Hom.image_mono
  rw [Hom.image_le_iff]
  intro x _
  rw [mem_past hY hf]
  intro j hj
  rw [← Hom.comp_apply, h j i hj]
  simp
