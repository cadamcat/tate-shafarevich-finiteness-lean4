-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.HX.Tel
public import OAI.NumberTheory.EllipticRank.HX.Integer

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

open Scale

namespace Hom
variable {X Y : C.Obj}

/-- Nonstandard telescoping of equality over the value-moderate integers.
In particular can identify a legal unital action with `scalar`. -/
theorem integer_constant (u : G.Integer → (X ⟶ₕ Y))
    (step : ∀ a, u (a+1) = u a) (a : G.Integer) (hu : Legal u) :
    u a = u 0 := by
  have bump (x z : G.Integer) :
      u (x+Integer.sum (fun _ : HFin (Integer.pos z) => 1)) = u x := by
    have k := ipred_constant (hu := by exact fun I => plot_fun fun J r x_1 a => Plot.app (hu J) (Plot.app (Plot.app (Integer.legal_add J) (legal_auto x J)) (Plot.app (Plot.app (Plot.app (Plot.app (Integer.legal_partSum J) (legal_auto (HFin
      (Integer.pos z)) J)) (plot_proof fun i => Integer.small_pos z)) (plot_fun fun J_1 r x a => legal_auto 1 J_1)) ‹Plot x_1›)))
      (fun p : IPred (HFin (Integer.pos z)) => u (x+Integer.partSum (fun _ => 1) p))
      (fun p i hi => by rw [Integer.partSum_plus (hf := by exact fun I => plot_fun fun J r x a => legal_auto 1 J) _ hi,add_comm 1,←add_assoc,step])
    rw [Integer.partSum_fullP,Integer.partSum_emptyP,add_zero] at k; exact k
  rw [←bump a (-a),←bump 0 a,zero_add,
    ← eq_add_of_sub_eq (Integer.pos_sub_neg a)]

variable (X)

def copies (n : ℕˢ) [G.Small (HFin n)] : X ⟶ₕ X := ∑ₕ _ : HFin n, id X

theorem legal_copies : Legal (@copies G kx C) := by unfold copies; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum J_2)
                                                      (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_2) (Plot.app
                                                      (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_proof fun i => x_2 i)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                                      (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                      (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (legal_id J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))

theorem copies_congr {m n : ℕˢ} [G.Small (HFin m)] [G.Small (HFin n)] (e : m = n) :
    copies X m = copies X n := by cases e; rfl

theorem copies_step {m n : ℕˢ} [G.Small (HFin m)] [G.Small (HFin n)] (e : m = n+1) :
    copies X m = copies X n + id X := by
  classical
  obtain ⟨r,a,inj,cover⟩ :
      ∃ (r : HFin n ⟶ᵢ HFin m) (a : HFin m),
        (∀ i j, r i = r j → i = j) ∧ ∀ j, j ≠ a ↔ ∃ i, r i = j := by
    (suffices q0 : ∀ {m n : ℕ}, m = n + OfNat.ofNat (nat_lit 1) → ∃ (r : Fin n → Fin m) (a : Fin m), (∀ (i j : Fin n), r i = r j → i = j) ∧ ∀ (j : Fin m), ¬j = a ↔ ∃ (i : Fin n), r i = j from (by
        set_option backward.isDefEq.respectTransparency false in
        let q19 := Arr (HFin n) (HFin m)
        have q90 := fun (q1 : ShelfModel.Stage) => have q88 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q86 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat n 1) _ q7 :); have q84 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) = q4 (q9.run i) + 1) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
          (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q9.run i))
          (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _
          (fun i => Fin (q2 (q9.run i))) q13 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q80 := (fun (q18 : NSA.Obj.El q19) (q20 : Reidx q9.stage) (q21 : (i : ShelfModel.Sample) → Fin (q4
          (q9.run (q20.run i))) → Fin (q2 (q9.run (q20.run i)))) (q22 : Rep q20.stage q18 q21) => have q78 := (fun (q23 : NSA.Obj.El (HFin m)) (q24 : Reidx q20.stage) (q25 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q20.run (q24.run i)))))
          (q26 : Rep q24.stage q23 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q20.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q9) q20) q24) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q53 := (fun (q29 : NSA.Obj.El (HFin n)) (q30 : Reidx q24.stage) (q31 : (i : ShelfModel.Sample) → Fin (q4 (q9.run
          (q20.run (q24.run (q30.run i)))))) (q32 : Rep q30.stage q29 q31) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q20) q24) q30 :); have q51 := (fun (q33 : NSA.Obj.El (HFin n)) (q34 : Reidx q30.stage)
          (q35 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q20.run (q24.run (q30.run (q34.run i))))))) (q36 : Rep q34.stage q33 q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q20.run
          (q24.run (q30.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q20) q24) q30) q34) :); have q38 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q4 (q9.run (q20.run (q24.run (q30.run (q34.run i)))))))
          (@Transfer.Prog.models_empty q34.stage) q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q9.run (q20.run (q24.run (q30.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage)
          (Rep.reidx q40 q34) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q2 (q9.run (q20.run
          (q24.run (q30.run (q34.run i))))))) q39 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q19 _ q18 _ (fun i => q21 (q24.run (q30.run (q34.run i)))) q43 (@Rep.reidx _ q19 _ q18 _ (@Rep.reidx _ q19 _ q18 _
          (@Rep.reidx _ q19 _ q18 q21 q22 q24) q30) q34) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin n) _ q29 _ (fun i => q31 (q34.run i)) q44 (@Rep.reidx _ _ _ q29 q31 q32 q34) :);
          have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin n) (HFin m) q18 q29) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin n) _ q33 _ q35 q44 q36 :);
          have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin n) (HFin m) q18 q33) _ q47 :); have q49 := (Transfer.tr_eq _ _ (ieval q18 q29) (ieval q18 q33) _ _ q46 q48 :); (Transfer.tr_arrow _ _ _ _ q49
          (@Transfer.tr_eq _ _ _ q29 q33 _ q35 (@Rep.reidx _ _ _ q29 q31 q32 q34) q36) :) :); (Transfer.tr_all (HFin n) _ (fun j => ieval q18 q29 = ieval q18 j → q29 = j) (fun i j => q21 (q24.run (q30.run i)) (q31 i) = q21 (q24.run
          (q30.run i)) j → q31 i = j) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q9) q20) q24) q30))) q51 :) :); have q54 := (Transfer.tr_all (HFin n) _ (fun i => ∀ (j : NSA.Obj.El (HFin n)), ieval q18 i = ieval q18 j → i = j) (fun i i_1 => ∀ (j : Fin (q4 (q9.run (q20.run (q24.run i))))), q21
          (q24.run i) i_1 = q21 (q24.run i) j → i_1 = j) q28 q53 :); have q76 := (fun (q55 : NSA.Obj.El (HFin m)) (q56 : Reidx q24.stage) (q57 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q20.run (q24.run (q56.run i))))))
          (q58 : Rep q56.stage q55 q57) => have q59 := (Transfer.tr_not _ _ (@Transfer.tr_eq _ _ _ q55 q23 q57 _ q58 (@Rep.reidx _ _ _ q23 q25 q26 q56)) :); have q74 := (fun (q60 : NSA.Obj.El (HFin n)) (q61 : Reidx q56.stage)
          (q62 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q20.run (q24.run (q56.run (q61.run i))))))) (q63 : Rep q61.stage q60 q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q20.run
          (q24.run (q56.run (q61.run i)))))) (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q20) q24) q56) q61) :); have q65 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q4 (q9.run (q20.run (q24.run (q56.run (q61.run i)))))))
          (@Transfer.Prog.models_empty q61.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q9.run (q20.run (q24.run (q56.run (q61.run i)))))) (@Transfer.Prog.models_empty q61.stage)
          (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q20) q24) q56) q61) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q2 (q9.run (q20.run (q24.run (q56.run (q61.run i))))))) q66 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q19 _ q18 _ (fun i => q21
          (q24.run (q56.run (q61.run i)))) q69 (@Rep.reidx _ q19 _ q18 _ (@Rep.reidx _ q19 _ q18 _ (@Rep.reidx _ q19 _ q18 q21 q22 q24) q56) q61) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
          (HFin n) _ q60 _ q62 q70 q63 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin n) (HFin m) q18 q60) _ q71 :); (Transfer.tr_eq _ _ (ieval q18 q60) _ _ _ q72 (@Rep.reidx _ _ _ q55 q57 q58 q61) :) :);
          have q75 := (Transfer.tr_ex (HFin n) _ (fun i => ieval q18 i = q55) (fun i i_1 => q21 (q24.run (q56.run i)) i_1 = q57 i) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q20) q24) q56))) q74 :); (Transfer.tr_iff _ _ _ _ q59 q75 :) :); have q77 := (Transfer.tr_all (HFin m) _ (fun j =>
          j ≠ q23 ↔ ∃ i, ieval q18 i = j) (fun i j => ¬j = q25 i ↔ ∃ i_1, q21 (q24.run i) i_1 = j) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q24.stage)
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q20) q24))) q76 :); (Transfer.tr_and _ _ _ _ q54 q77 :) :); (Transfer.tr_ex (HFin m) _ (fun a => (∀ (i j : NSA.Obj.El (HFin n)), ieval q18 i = ieval q18 j → i = j) ∧ ∀ (j : NSA.Obj.El
          (HFin m)), j ≠ a ↔ ∃ i, ieval q18 i = j) (fun i a => (∀ (i_1 j : Fin (q4 (q9.run (q20.run i)))), q21 i i_1 = q21 i j → i_1 = j) ∧ ∀ (j : Fin (q2 (q9.run (q20.run i)))), ¬j = a ↔ ∃ i_1, q21 i i_1 = j)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ m _ (Rep.reidx q3 q9) q20))) q78 :) :); have q81 := (@Transfer.tr_ex q9.stage q19
          (fun i => Fin (q4 (q9.run i)) → Fin (q2 (q9.run i))) (fun r => ∃ a, (∀ (i j : NSA.Obj.El (HFin n)), ieval r i = ieval r j → i = j) ∧ ∀ (j : NSA.Obj.El (HFin m)), j ≠ a ↔ ∃ i, ieval r i = j) (fun i r => ∃ a, (∀ (i_1 j : Fin (q4
          (q9.run i))), r i_1 = r j → i_1 = j) ∧ ∀ (j : Fin (q2 (q9.run i))), ¬j = a ↔ ∃ i_1, r i_1 = j) q17 q80 :); have q83 := (Transfer.finish _ _ q81 (fun (q82 : ShelfModel.Sample) => q0 (q10 q82)) :);
          (Transfer.doneBase q9.stage _ q83 :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_eq _ _ _ _ _ _ q3 q8) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q86 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q88 :)
        exact Transfer.doneClose _ _ q90); rename_i qc1 qc0; clear m n qc1 qc0 e; intro m n e); subst m
    exact ⟨Fin.succ,0,fun _ _ h => Fin.succ_injective n h,
      Fin.cases (by simp) (fun i => by simp)⟩
  have one (j : HFin m) :
      (∑ₕ i, if r i = j then id X else 0) + (if a = j then id X else 0) = id X := by
    by_cases h : j = a
    · subst j
      have nr i : r i ≠ a := fun hi => (cover _).mpr ⟨i,hi⟩ rfl
      simp [nr]
    rw [if_neg (Ne.symm h),add_zero]
    obtain ⟨i,rfl⟩ := (cover j).mp h
    rw [sum_eq_single i,if_pos rfl]
    intro i' h'; rw [if_neg (mt (inj i' i) h')]
  unfold copies
  rw [←sum_congr one,sum_add (hf := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum J) (legal_auto (HFin n) J)) (plot_proof fun i => ‹Scale.Small G (HFin n)›)) (legal_auto X J))
                                         (legal_auto X J)) (plot_fun fun J_1 r_2 x_1 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto (HFin m) J_1)) (Plot.app (legal_ieval_const r J_1) ‹Plot x_1›)) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) (legal_auto (id X) J_1) (legal_auto 0 J_1)))
    (hg := by exact fun I => plot_fun fun J r x a_1 => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (HFin m) J)) (legal_auto a J)) ‹Plot x›) (legal_auto (id X) J) (legal_auto 0 J)),sum_comm
    (ha := by exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto (HFin m) J_1)) (Plot.app (legal_ieval_const r J_1) ‹Plot x_1›)) (Plot.app
                (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) (legal_auto (id X) J_1) (legal_auto 0 J_1))]
  simp

/-- Natural action on `X` by a value-moderate integer. Laws via
  `integer_constant`, reducing to adding one (`scalar_step`). -/
def scalar (a : G.Integer) : X ⟶ₕ X := copies X a.pos - copies X (Integer.pos (-a))

theorem legal_scalar : Legal (@scalar G kx C) := by unfold scalar; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                      (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → Integer G) (a : Plot x_1) => Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                      (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Plot.app (legal_copies J_1)
                                                      (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Integer.legal_pos J_1) ‹Plot x_1›)) (plot_proof fun (i : NSA.Obj.El ↑J_1) =>
                                                      Integer.small_pos (x_1 i)))) (Plot.app (Plot.app (Plot.app (legal_copies J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app
  (Integer.legal_pos J_1) (Plot.app (Integer.legal_neg J_1) ‹Plot x_1›))) (plot_proof fun (i : NSA.Obj.El ↑J_1) => (fun {G : Scale} (a : Integer G) => Integer.small_pos (-a)) (x_1 i)))

@[simp] theorem scalar_zero : scalar X 0 = 0 := by
  unfold scalar; apply sub_eq_zero.mpr; apply copies_congr; rw [neg_zero]

theorem scalar_step (a : G.Integer) : scalar X (a+1) = scalar X a + id X := by
  have h :
      Integer.pos (a+1) = a.pos+1 ∧ Integer.pos (-(a+1)) = Integer.pos (-a) ∨
      Integer.pos (a+1) = a.pos ∧ Integer.pos (-a) = Integer.pos (-(a+1))+1 := by
    simp only [Integer.pos,Subring.coe_add,Subring.coe_neg,Subring.coe_one]
    generalize (a : ℤˢ) = z
    (suffices q0 : ∀ (z : ℤ), Int.toNat (z + 1) = Int.toNat z + 1 ∧ Int.toNat (-(z + 1)) = Int.toNat (-z) ∨ Int.toNat (z + 1) = Int.toNat z ∧ Int.toNat (-z) = Int.toNat (-(z + 1)) + 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := z + 1
        have q10 := @instAddHy._proof_1 ℕ instAddNat (Integer.posZ z) 1
        let q15 := -q4
        have q16 := @instNegHy._proof_1 ℤ SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg q4
        have q19 := @instNegHy._proof_1 ℤ SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg z
        have q24 := @instAddHy._proof_1 ℕ instAddNat (Integer.posZ q15) 1
        have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 z q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ z _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q5 (@Transfer.tr_std q1 ℤ 1) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instCommRing.toAdd z 1) _ q6 :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q4 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (Integer.posZ._proof_1 q4) _ q8 :);
          have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (Integer.posZ._proof_1 z) _ q5 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Integer.posZ z) _ (fun i => Int.toNat (q2 i))
          (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q12 (@Transfer.tr_std q1 ℕ 1) :); have q14 := (Transfer.tr_eq _ _ (Integer.posZ q4) _ _ _ q9
          (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q15 _ (fun i => -(q2 i + 1)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q8) :);
          have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Integer.posZ._proof_1 q15) _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-z) _ (fun i => -q2 i) (@Transfer.Prog.models_empty q1)
          (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q5) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Integer.posZ._proof_1 (-z)) _ q20 :); have q22 := (Transfer.tr_eq _ _ (Integer.posZ q15) (Integer.posZ (-z)) _ _ q18 q21 :);
          have q23 := (Transfer.tr_eq _ _ (Integer.posZ q4) (Integer.posZ z) _ _ q9 q11 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ q24 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) q18) (@Transfer.tr_std q1 ℕ 1)) :); have q26 := (Transfer.tr_eq _ _ (Integer.posZ (-z)) _ _ _ q21 q25 :); have q27 := (Transfer.tr_or _ _ _ _
          (Transfer.tr_and _ _ _ _ q14 q22) (Transfer.tr_and _ _ _ _ q23 q26) :); have q29 := (Transfer.finish _ _ q27 (fun (q28 : ShelfModel.Sample) => q0 (q2 q28)) :); (Transfer.doneBase q1 _ q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q30 :)
        exact Transfer.doneClose _ _ q32); clear z; intro z); omega
  unfold scalar
  rcases h with h|h
  · rw [copies_step X h.1,copies_congr X h.2,add_sub_right_comm]
  · rw [copies_congr X h.1,copies_step X h.2,←sub_sub,sub_add_cancel]

@[simp] theorem scalar_one : scalar X 1 = id X := by
  have h := scalar_step X 0
  rw [zero_add,scalar_zero,zero_add] at h
  exact h

variable (a b : G.Integer)

@[simp] theorem scalar_add : scalar X (a+b) = scalar X a + scalar X b := by
  have h := integer_constant (hu := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J) (legal_auto X J)) (legal_auto X J)) (Plot.app (Plot.app (legal_scalar J) (legal_auto X J)) (Plot.app
                                         (Plot.app (Integer.legal_add J) (legal_auto a J)) ‹Plot x›))) (Plot.app (Plot.app (legal_scalar J) (legal_auto X J)) ‹Plot x›)) (fun z => scalar X (a+z) - scalar X z)
    (fun z => by rw [←add_assoc,scalar_step,scalar_step,add_sub_add_right_eq_sub]) b
  rw [add_zero,scalar_zero,sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

@[simp] theorem scalar_neg : scalar X (-a) = -scalar X a :=
  eq_neg_of_add_eq_zero_left (by rw [←scalar_add,neg_add_cancel,scalar_zero])

@[simp] theorem scalar_sub : scalar X (a-b) = scalar X a - scalar X b := by
  rw [sub_eq_add_neg,scalar_add,scalar_neg,sub_eq_add_neg]

@[simp] theorem scalar_mul : scalar X (a*b) = (scalar X a).comp (scalar X b) := by
  apply sub_eq_zero.mp
  rw [integer_constant (hu := by exact fun I => plot_fun fun J r x a_1 => (Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J) (legal_auto X J) :) (legal_auto X J) :) (Plot.app (Plot.app (legal_scalar J) (legal_auto X J) :) (Plot.app
                                                                             (Plot.app (Integer.legal_mul J) (legal_auto a J) :) a_1 :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J) :)
    (legal_auto X J) :) (legal_auto X J) :) (legal_auto (scalar X a) J) :) (Plot.app (Plot.app (legal_scalar J) (legal_auto X J) :) a_1 :) :) :)) (fun z => scalar X (a*z) - (scalar X a).comp (scalar X z)) (by
    intro z; rw [mul_add,mul_one,scalar_add,scalar_step]; ext; simp)]
  rw [mul_zero]; ext; simp

theorem scalar_natural {X : C.Obj} (f : X ⟶ₕ Y) (a : G.Integer) :
    f.comp (scalar X a) = (scalar Y a).comp f := by
  apply sub_eq_zero.mp
  rw [integer_constant (hu := by exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J) (legal_auto X J) :) (legal_auto Y J) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J)
                                                                           (legal_auto X J) :) (legal_auto X J) :) (legal_auto Y J) :) (legal_auto f J) :) (Plot.app (Plot.app (legal_scalar J) (legal_auto X J) :) a :) :) :) (Plot.app
    (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J) :) (legal_auto Y J) :) (legal_auto Y J) :) (Plot.app (Plot.app (legal_scalar J) (legal_auto Y J) :) a :) :) (legal_auto f J) :) :)) (fun z => f.comp
    (scalar X z) - (scalar Y z).comp f)
    (fun z => by rw [scalar_step,scalar_step]; ext; simp)]
  ext; simp

theorem scalar_natural_apply {X : C.Obj} (f : X ⟶ₕ Y) (a : G.Integer) (x : X.El s) :
    f (scalar X a x) = scalar Y a (f x) := by
  rw [←comp_apply,scalar_natural,comp_apply]

theorem scalar_widen_sum {H : Scale} (h : H ≤ G)
    [H.Small I] [G.Small I] {u : I → H.Integer}
    (hu : Legal u) :
    scalar X ((Integer.sum u).widen h) = ∑ₕ i, scalar X ((u i).widen h) := by
  have e := sum_of_steps (hu := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_scalar J) (legal_auto X J)) (Plot.app (Plot.app (Integer.legal_widen J) (plot_proof fun i => h)) (Plot.app (Plot.app (Plot.app (Plot.app
    (Integer.legal_partSum J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small H I›)) (hu J)) ‹Plot x›))) (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_scalar J) (legal_auto X J)) (Plot.app (Plot.app
    (Integer.legal_widen J) (plot_proof fun i => h)) (Plot.app (hu J) ‹Plot x›)))
    (fun p => scalar X ((Integer.partSum u p).widen h))
    (fun i => scalar X ((u i).widen h))
    (fun p i hi => by rw [Integer.partSum_plus (hf := by exact fun I => hu I) u hi,←scalar_add]; rfl)
  rw [Integer.partSum_emptyP,Integer.partSum_fullP,
    show Integer.widen h 0 = 0 from rfl,scalar_zero,add_zero] at e
  exact e

theorem scalar_sum [G.Small I] {u : I → G.Integer}
    (hu : Legal u) :
    scalar X (Integer.sum u) = ∑ₕ i, scalar X (u i) :=
  scalar_widen_sum X (le_refl G) hu

end Hom
end OAI.NumberTheory.RankCircuits.HX
