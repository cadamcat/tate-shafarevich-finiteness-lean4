-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.HX.SumHom
public import OAI.NumberTheory.RankCircuits.HPerm
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA Growth Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj}
variable {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

theorem sum_reindex (e : HEquiv I J) (f : J → (X ⟶ₕ Y)) (hf : Legal f) :
    (∑ₕ i, f (e i)) = ∑ₕ j, f j := by
  classical
  calc
    _ = ∑ₕ i, ∑ₕ j, (if e i = j then f j else 0) := by simp
    _ = _ := by
      rw [sum_comm (ha := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2) (legal_auto J J_2)) (Transfer.Prog.plot_read
                               ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))
                               (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                               (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) e) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
                               (plot_id J_2)))))) ‹Plot x_1›) (Plot.app (hf J_2) ‹Plot x_1›) (legal_auto 0 J_2))]; apply sum_congr; intro j
      rw [sum_eq_single (hsymm e j)]
      · simp
      intro i hi
      have : e i ≠ j := by intro h; subst j; simp at hi
      simp [this]

theorem sum_pair (f : (I ×ᵢ J) → (X ⟶ₕ Y)) (hf : Legal f) :
    (∑ₕ x, f x) = ∑ₕ i, ∑ₕ j, f (ipair i j) := by
  classical
  calc
    _ = ∑ₕ x, ∑ₕ i, ∑ₕ j, (if ipair i j = x then f x else 0) := by
      apply sum_congr; intro x
      have hx (i j) : ipair i j = x ↔ i = ifst x ∧ j = isnd x := by
        (suffices q0 : ∀ {I J : Type} (i : I) (j : J) (x : I × J), (i, j) = x ↔ i = x.1 ∧ j = x.2 from (by
            set_option backward.isDefEq.respectTransparency false in
            have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q36 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q35 := (fun (q6 : Reidx q1)
              (q7 : (i : ShelfModel.Sample) → q2 (q6.run i)) (q8 : Rep q6.stage i q7) => have q33 := (fun (q9 : Reidx q6.stage) (q10 : (i : ShelfModel.Sample) → q4 (q6.run (q9.run i))) (q11 : Rep q9.stage j q10) =>
              have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q6) q9) :);
              have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q4 (q6.run (q9.run i))) q12 (Rep.reidx (Rep.reidx q5 q6) q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
              ρ.1.2 × ρ.2) _ _ q13 :); have q32 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q6.run (q9.run (q15.run i))) × q4 (q6.run (q9.run (q15.run i)))) (q17 : Rep q15.stage x q16) =>
              have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run (q9.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q9) q15) :);
              have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q4 (q6.run (q9.run (q15.run i)))) q18 (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q9) q15) :);
              have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q7 (q9.run (q15.run i))) q19 (Rep.reidx (Rep.reidx q8 q9) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q10
              (q15.run i)) q20 (Rep.reidx q11 q15) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J i j) _ q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I J x) _
              (@Transfer.Prog.models_push _ _ _ _ _ x _ q16 q19 q17) :); have q24 := (Transfer.tr_eq _ _ _ (ifst x) _ _ (Rep.reidx (Rep.reidx q8 q9) q15) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I J x) _
              (@Transfer.Prog.models_push _ _ _ _ _ x _ q16 q19 q17) :); have q26 := (Transfer.tr_eq _ _ _ (isnd x) _ _ (Rep.reidx q11 q15) q25 :); have q27 := (Transfer.tr_iff _ _ _ _ (Transfer.tr_eq _ _ (ipair i j) _ _ _ q22 q17)
              (Transfer.tr_and _ _ _ _ q24 q26) :); have q30 := (fun (q28 : ShelfModel.Sample) => @q0 (q2 (q6.run (q9.run (q15.run q28)))) (q4 (q6.run (q9.run (q15.run q28)))) (q7 (q9.run (q15.run q28))) (q10 (q15.run q28)) (q16 q28) :);
              (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q27 q30) :) :); (Transfer.discharge _ _ (ProdObj I J) _ _ q14 q32 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q5 q6) q33 :) :);
              (Transfer.discharge _ _ _ _ _ q3 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q38 :)
            exact Transfer.doneClose _ _ q40); rename_i qc1 qc0; clear I J qc1 qc0 sum_pair f hf x i j; intro I J i j x); cases x; simp
      rw [sum_eq_single (ifst x)]
      · simp [hx]
      intro i hi; simp [hx,hi]
    _ = _ := by
      rw [sum_comm (ha := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum J_2) (legal_auto J J_2)) (plot_proof fun i => ‹Scale.Small G J›))
                               (legal_auto X J_2)) (legal_auto Y J_2)) (plot_fun fun J_3 r_1 x_2 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_3) (legal_auto (I ×ᵢ J) J_3)) (Transfer.Prog.plot_read
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
        (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3)))) ‹Plot x_2›))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
        (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Plot.app (hf J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3)))))
        (legal_auto 0 J_3)))]; apply sum_congr; intro i
      rw [sum_comm (ha := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2) (legal_auto (I ×ᵢ J) J_2)) (Transfer.Prog.plot_read
                               ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
                               ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) i) J_2) ‹Plot x_1›))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
                               (plot_id J_2)))) (Plot.app (hf J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) (legal_auto 0 J_2))]; simp

theorem sum_bool (f : fixed Bool → (X ⟶ₕ Y)) :
    (∑ₕ x, f x) = f (std false) + f (std true) := by
  classical
  calc
    _ = ∑ₕ x, ((if x = std false then f (std false) else 0) +
        (if x = std true then f (std true) else 0)) := by
      apply sum_congr; intro x
      have ne : std false ≠ std true := by (suffices q0 : ¬false = true from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                               have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                               have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q2)
                                               exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); simp
      obtain e | e : x = std false ∨ x = std true := by (suffices q0 : ∀ (x : Bool), x = false ∨ x = true from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 x q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3
                                                              (@Transfer.tr_std q1 Bool false) :); have q5 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 Bool true) :); have q7 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q4 q5)
                                                              (fun (q6 : ShelfModel.Sample) => q0 (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q8 :)
                                                            exact Transfer.doneClose _ _ q10); clear x; intro x); simp
      · simp [e,ne]
      · simp [e,ne.symm]
    _ = _ := by rw [sum_add (hf := by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (fixed Bool) J)) ‹Plot x›) (legal_auto (std false) J)) (legal_auto (f (std false)) J) (legal_auto 0 J)) (hg := by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (fixed Bool) J)) ‹Plot x›) (legal_auto (std true) J)) (legal_auto (f (std true)) J) (legal_auto 0 J))]; simp

/-- Sum indexed by a power of two: if doubling is mono the
sum of constant copies has no more kernel than the original. -/
theorem copies_two_ker (two : (id Y + id Y).ker = ⊥)
    (f : X ⟶ₕ Y) (b : ℕˢ) [G.Small (HFin (2^b))] :
    (∑ₕ _ : HFin (2^b), f).ker = f.ker := by
  let n (i : ℕˢ) : ℕˢ := 2^(min i b)
  have mod : G.Mod (2^b : ℕˢ) := by
    simpa using G.small_mod (HFin (2^b))
  have small (i) : G.Small (HFin (n i)) := by
    have le : (n i : ℝˢ) ≤ (2^b : ℕˢ) := by
      unfold n
      (suffices q0 : ∀ (i b : ℕ), LE.le (α := ℝ) (Nat.cast (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (min i b))) (Nat.cast (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) b)) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          let q7 : (NSA.Obj.El (fixed ℕ)) := 2 ^ min i b
          have q17 := @hnatCast._proof_1 ℝ Real.instNatCast ((2 ^ b : (NSA.Obj.El (fixed ℕ))) :)
          have q29 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q27 := (fun
            (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q25 := (fun (q4 : ShelfModel.Sample → ℕ)
            (q5 : Rep q1 b q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q4 q9 q5 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat i b) _ q10 :);
            have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min i b) _ (fun i => min (q2 i) (q4 i)) q8 q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (min i b)) _ q12 :);
            have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ ((fun i => Nat.cast 2 ^ min (q2 i) (q4 i) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q13 :);
            have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q7) _ ((fun i => Nat.cast (Nat.cast 2 ^ min (q2 i)
            (q4 i)) : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q1) q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 b) _ (@Transfer.Prog.models_push q1 _ _ _ _ b _ q4 q8 q5) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ b : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q4 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q18 :);
            have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hnatCast (2 ^ b) : (Hy ℝ)) :) _ ((fun i => Nat.cast (Nat.cast 2 ^ q4 i) : (ShelfModel.Sample → ℝ)) :) q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q19) :);
            have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 (q2 q22) (q4 q22) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q21 q23) :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
          exact Transfer.doneClose _ _ q29); rename_i qc0; clear b qc0 n mod i; intro i b)
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)
    exact Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (Hy ℝ) := hnatCast (n i)
                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                let q6 := Tropic.Step.one q5
                                have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                have q11 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (2 ^ b)) fun h => Tropic.Op.sub q5 q2 (hnatCast
                                  (2 ^ b))) } : (Tropic.Basis q5)) :) 2 ((hnatCast (2 ^ b) : (Hy ℝ)) :) 7 rfl rfl
                                have q12 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (2 ^ b)) fun h => Tropic.Op.sub q5 q2 (hnatCast
                                  (2 ^ b))) } : (Tropic.Basis q5)) :) 3 (Tropic.Op.sub q5 q2 (hnatCast (2 ^ b)) :) 7 rfl rfl
                                have q13 := Tropic.Op.leSub q5 q2 ((hnatCast (2 ^ b) : (Hy ℝ)) :)
                                have q14 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast (2 ^ b))) :) q13 le
                                have q23 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (2 ^ b)) fun h => Tropic.Op.sub q5 q2 (hnatCast
                                  (2 ^ b))) } : (Tropic.Basis q5)) :) 0 q6 7 rfl rfl
                                have q26 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (2 ^ b)) fun h => Tropic.Op.sub q5 q2 (hnatCast
                                  (2 ^ b))) } : (Tropic.Basis q5)) :) 1 q2 7 rfl rfl
                                have q27 := Tropic.checked q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (2 ^ b)) fun h => Tropic.Op.sub q5 q2 (hnatCast
                                  (2 ^ b))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                have q29 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (n i)) q17 :); (Tropic.Step.cmp_z q5
                                  (Scale.v G) q2 q6 q1 q18 :) :); have q21 := (fun (q9 : (¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast (2 ^ b)) :)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q12 q14) :); have q16 := (Tropic.Lin.plus _ _ _ _ _
                                  (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                                  (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (2 ^ b)) fun h =>
                                  Tropic.Op.sub q5 q2 (hnatCast (2 ^ b))) } : (Tropic.Basis q5)) :) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q5
                                  (Scale.v G) q2 q6 q1) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q23 mod q22 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q25 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.weak q5 _ _ _ q2 _
                                  (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                  have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q26 q1 q8 _ q25 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                exact Classical.byContradiction q29))
  let c (i) := ∑ₕ _ : HFin (n i), f
  have start : c 0 = f := by
    obtain ⟨x,hx⟩ : ∃ x : HFin (n 0), ∀ y, y = x := by
      unfold n; (suffices q0 : ∀ (x14 : ℕ), @Exists (@Fin (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@min ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x14))) (fun (x : @Fin (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@min ℕ _
                   (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x14))) => ∀ (y : @Fin (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@min ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x14))), y = x) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q9 : (NSA.Obj.El (fixed ℕ)) := 2 ^ min 0 b
                    let q13 := HFin q9
                    have q36 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :);
                      have q34 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 b q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat 0 b) _ (@Transfer.Prog.models_push q1 _ _ _ _ b _ q2
                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min 0 b) _ (fun i => min 0
                      (q2 i)) q5 q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (min 0 b)) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ ((fun i =>
                      Nat.cast 2 ^ min 0 (q2 i) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q30 := (fun (q12 : NSA.Obj.El q13)
                      (q14 : Reidx q1) (q15 : ((i : ShelfModel.Sample) → Fin (Nat.cast 2 ^ min 0 (q2 (q14.run i))) :)) (q16 : Rep q14.stage q12 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i =>
                      Nat.cast 2) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℕ (Nat.cast 2)) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat 0 b) _
                      (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ b q2 q3 q14)) :);
                      have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min 0 b) _ (fun i => min 0 (q2 (q14.run i))) q17 q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2
                      (min 0 b)) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ ((fun i => Nat.cast 2 ^ min 0 (q2 (q14.run i)) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q14.stage) q20 :);
                      have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q28 := (fun (q23 : NSA.Obj.El q13) (q24 : Reidx q14.stage) (q25 : ((i : ShelfModel.Sample) → Fin (Nat.cast 2 ^ min 0 (q2 (q14.run
                      (q24.run i)))) :)) (q26 : Rep q24.stage q23 q25) => Transfer.tr_eq _ _ _ _ _ _ q26 (@Rep.reidx _ q13 _ q12 q15 q16 q24) :); (Transfer.tr_all q13 _ (fun y => y = q12) (fun i y => y = q15 i) q22 q28 :) :);
                      have q31 := (Transfer.tr_ex q13 _ (fun x => ∀ (y : NSA.Obj.El q13), y = x) (fun i x => ∀ (y : Fin (Nat.cast 2 ^ min 0 (q2 i))), y = x :) q11 q30 :); have q33 := (Transfer.finish _ _ q31 (fun
                      (q32 : ShelfModel.Sample) => q0 (q2 q32)) :); (Transfer.doneBase q1 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
                    exact Transfer.doneClose _ _ q36); rename_i qc0; clear b qc0 n mod small c; intro b); rw [min_eq_left (Nat.zero_le b), pow_zero]; exact ⟨0,fun _ => Subsingleton.elim ..⟩
    exact sum_eq_single x fun y hy => (hy (hx y)).elim
  have stop : c b = ∑ₕ _ : HFin (2^b), f := by
    obtain ⟨e⟩ : Nonempty (HEquiv (HFin (n b)) (HFin (2^b))) := by
      unfold n; rw [min_self]; (suffices q0 : ∀ (b : ℕ), Nonempty (Fin (Nat.cast (nat_lit 2) ^ b) ≃ Fin (Nat.cast (nat_lit 2) ^ b)) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q8 := HFin (2 ^ b)
                                   have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 b q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 b) _
                                     (@Transfer.Prog.models_push q1 _ _ _ _ b _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
                                     have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ b : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q5 :);
                                     have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Fin (Nat.cast 2 ^ q2 i) :)
                                     (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Fin (Nat.cast 2 ^ q2 i) :) q9 q7 :);
                                     have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q10 :); have q13 := (Transfer.finish _ _ (Transfer.tr_nonempty (HEquiv q8 q8) _ q11) (fun (q12 : ShelfModel.Sample) => q0
                                     (q2 q12)) :); (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
                                   exact Transfer.doneClose _ _ q16); rename_i qc0; clear b qc0 n mod small c start; intro b); exact ⟨Equiv.refl _⟩
    exact sum_reindex (hf := by exact fun I => plot_fun fun J r x a => legal_auto f J) e (fun _ => f)

  have step (i) (hi : i < b) : (c (i+1)).ker = (c i).ker := by
    have z : c (i+1) = (id Y + id Y).comp (c i) := by
      obtain ⟨e⟩ : Nonempty (HEquiv (fixed Bool ×ᵢ HFin (n i)) (HFin (n (i+1)))) := by
        unfold n; (suffices q0 : ∀ (x18 : ℕ), ∀ (x19 : ℕ), (x18 < x19) → @Nonempty (@Equiv (Bool × Fin (Nat.cast (nat_lit 2) ^ min x18 x19)) (@Fin (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@min ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x18 (@OfNat.ofNat ℕ
                     (nat_lit 1) One.toOfNat1)) x19)))) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q19 : (NSA.Obj.El (fixed ℕ)) := 2 ^ min i b
                      let q24 := ProdObj (fixed Bool) (HFin q19)
                      let q26 := min (i + 1) b
                      let q36 := HFin (2 ^ q26)
                      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 b q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q4 q6 q5 :);
                        have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q42 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _
                        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type Bool) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                        (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℕ (Nat.cast 2)) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2
                        (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
                        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat i b) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min i b) _ (fun i => min (q2 (q9.run i)) (q4
                        (q9.run i))) q13 q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (min i b)) _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ ((fun i =>
                        Nat.cast 2 ^ min (q2 (q9.run i)) (q4 (q9.run i)) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q9.stage) q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :);
                        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q19) _ (fun i => Fin (Nat.cast 2 ^ min (q2 (q9.run i)) (q4 (q9.run i))) :) q11 q21 :);
                        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => Bool × Fin (Nat.cast 2 ^ min (q2
                        (q9.run i)) (q4 (q9.run i))) :) (@Transfer.Prog.models_empty q9.stage) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q14 (@Transfer.tr_std q9.stage ℕ 1) :);
                        have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (i + 1) _ (fun i => q2 (q9.run i) + 1)
                        (@Transfer.Prog.models_empty q9.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q4 (q9.run i)) q29 (Rep.reidx q5 q9) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
                        (@instMinHy._proof_1 ℕ instMinNat (i + 1) b) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => min (q2 (q9.run i) + 1) (q4 (q9.run i))) q13 q31 :);
                        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q26) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ q26 : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i =>
                        Nat.cast 2 ^ min (q2 (q9.run i) + 1) (q4 (q9.run i)) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q9.stage) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :);
                        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q36 _ (fun i => Fin (Nat.cast 2 ^ min (q2 (q9.run i) + 1) (q4 (q9.run i))) :) q25 q35 :); have q38 := (Transfer.Prog.rep_readType _
                        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q37 :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 _ _ (q10 q39) :); have q41 := (Transfer.finish _ _ (Transfer.tr_nonempty (HEquiv q24 q36) _ q38) q40 :);
                        (Transfer.doneBase q9.stage _ q41 :) :); (Transfer.dischargeProof _ _ _ hi _ q8 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q45 :)
                      exact Transfer.doneClose _ _ q47); rename_i qc0; clear b qc0 n mod small c start stop i hi; intro i b hi)
        rw [min_eq_left hi.le, min_eq_left hi]
        exact ⟨Fintype.equivOfCardEq (by simp [pow_succ'])⟩
      unfold c
      rw [← sum_reindex (hf := by exact fun I => plot_fun fun J r x a => legal_auto f J) e _, sum_pair (hf := by exact fun I => plot_fun fun J r x a => legal_auto f J) _, sum_bool]
      ext; simp
    rw [z,ker,preimage_comp,←ker,two]; rfl
  have lb : (b : ℝˢ) ≤ (2^b : ℕˢ) := by (suffices q0 : ∀ (b : ℕ), LE.le (α := ℝ) (Nat.cast b) (Nat.cast (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) b)) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            have q8 := @hnatCast._proof_1 ℝ Real.instNatCast ((2 ^ b : (NSA.Obj.El (fixed ℕ))) :)
                                            have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 b q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast b) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                              (fixed ℝ) _ (hnatCast b) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 b) _
                                              (@Transfer.Prog.models_push q1 _ _ _ _ b _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
                                              have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ b : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :)
                                              (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hnatCast (2 ^ b) : (Hy ℝ)) :) _ ((fun i => Nat.cast
                                              (Nat.cast 2 ^ q2 i) : (ShelfModel.Sample → ℝ)) :) q6 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q10) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :);
                                              have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 (q2 q13)) :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                            exact Transfer.doneClose _ _ q17); rename_i qc0; clear b qc0 n mod small c start stop step; intro b); exact_mod_cast (Nat.lt_two_pow_self (n:=b)).le
  have h := Legal.descend (f:=fun i => (c i).ker.dim)
    (by unfold c n; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (legal_ker J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app
      (Plot.app (legal_sum J) (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
      (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty 2) J) (Transfer.Prog.plot_read
      ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›)
      (legal_auto b J)))))))) (plot_proof fun i => small (x i))) (legal_auto X J)) (legal_auto Y J)) (plot_fun fun J_1 r x_1 a => legal_auto f J_1)))) (n:=b) (by 
                                      (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : (Hy ℝ) := hnatCast b
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       let q6 := Tropic.Step.one q5
                                       have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                       have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       have q11 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (2 ^ b)) fun h => Tropic.Op.sub q5 q2 (hnatCast
                                         (2 ^ b))) } : (Tropic.Basis q5)) :) 2 ((hnatCast (2 ^ b) : (Hy ℝ)) :) 7 rfl rfl
                                       have q12 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (2 ^ b)) fun h => Tropic.Op.sub q5 q2 (hnatCast
                                         (2 ^ b))) } : (Tropic.Basis q5)) :) 3 (Tropic.Op.sub q5 q2 (hnatCast (2 ^ b)) :) 7 rfl rfl
                                       have q13 := Tropic.Op.leSub q5 q2 ((hnatCast (2 ^ b) : (Hy ℝ)) :)
                                       have q14 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast (2 ^ b))) :) q13 lb
                                       have q23 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (2 ^ b)) fun h => Tropic.Op.sub q5 q2 (hnatCast
                                         (2 ^ b))) } : (Tropic.Basis q5)) :) 0 q6 7 rfl rfl
                                       have q26 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (2 ^ b)) fun h => Tropic.Op.sub q5 q2 (hnatCast
                                         (2 ^ b))) } : (Tropic.Basis q5)) :) 1 q2 7 rfl rfl
                                       have q27 := Tropic.checked q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (2 ^ b)) fun h => Tropic.Op.sub q5 q2 (hnatCast
                                         (2 ^ b))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 7 1)))))) 7 rfl rfl
                                       have q29 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast b) q17 :); (Tropic.Step.cmp_z q5
                                         (Scale.v G) q2 q6 q1 q18 :) :); have q21 := (fun (q9 : (¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast (2 ^ b)) :)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q12 q14) :);
                                         have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _
                                         (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5
                                         (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (2 ^ b)) fun h => Tropic.Op.sub q5 q2 (hnatCast
                                         (2 ^ b))) } : (Tropic.Basis q5)) :) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q5
                                         (Scale.v G) q2 q6 q1) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q23 mod q22 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q25 := (Tropic.Mag.plus _ _ _ _ q24 _
                                         (@Tropic.Mag.weak q5 _ _ _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                         have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q26 q1 q8 _ q25 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                       exact Classical.byContradiction q29)) (fun i hi => by rw [step i hi])
  rw [stop,start] at h
  refine Eq.symm (Sub.eq_of_le_of_dim_ge ?_ h)
  apply Sub.le_iff.mpr
  intro x hx
  simp at hx
  rw [mem_ker,sum_apply (hf := by exact fun I => plot_fun fun J r x a => legal_auto f J)]; simp [hx]

end OAI.NumberTheory.RankCircuits.HX.Hom
