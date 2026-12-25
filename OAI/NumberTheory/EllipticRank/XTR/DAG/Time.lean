-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Writes

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth

variable {G H : Scale} {n : ℕˢ} {I : NSA.Obj} [Testable I]

theorem stamp_test (m : G.Mod n) : Testable (HFin (n+1)) := by
  have := Scale.small_hFin (show G.Mod ((n+1:ℕˢ) : ℝˢ) by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 : (Hy ℝ) := hnatCast n + 1
                                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                      let q6 := Tropic.Step.one q5
                                                                      have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                      let q10 := Tropic.Step.two q5
                                                                      have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 2 (hnatCast n) 7 rfl rfl
                                                                      have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 0 q6 7 rfl rfl
                                                                      have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 1 q2 7 rfl rfl
                                                                      have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Obj.El (fixed ℝ)) q2)
                                                                      have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                                      have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 7 1)))))) 7 rfl rfl
                                                                      have q27 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q16 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _
                                                                        (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q12 q2 _ q13 q1 q8 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 q6 _ q12 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)
                                                                        (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q21 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast n)) => have q19 := (Tropic.Lin.plus _ _ _ _
                                                                        (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q18) (Tropic.Pack.spot (Nat.pow 7 2))
                                                                        (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _
                                                                        (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                                                                        (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 m q22 (Tropic.Mag.rootMark q5
                                                                        (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5
                                                                        (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q1 q8 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                                      exact Classical.byContradiction q27))
  exact Scale.Small.testable G _

theorem time_max [Nonempty I] (m : G.Mod n)
    {f : ℕˢ → I → H.R} (lf : Legal f) :
    ∃ i : ℕˢ → I, Legal i ∧ ∀ t ≤ n, ∀ j, f t j ≤ f t (i t) := by
  have := stamp_test m
  obtain ⟨j,lj,k⟩ := Legal.choose_max (f := fun t : HFin (n+1) => f (hval t))
    (by exact fun I_1 => plot_fun fun J r x a => Plot.app (lf J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n + 1)) J) ‹Plot x›))) (by exact fun I_1 => plot_fun fun J r x a => legal_auto I J)
  exact ⟨fun t => j (stamp n t), by exact fun I_1 => plot_fun fun J r x a => Plot.app (lj J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, Nat.lt_succ_of_le
                                      (Nat.min_le_right ρ.2 ρ.1.2)⟩) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                      (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›)), fun t l i => by
    simpa [min_eq_left l] using k (stamp n t) i⟩

theorem descend_max (gh : G ≤ H) (m : G.Mod n) {f : ℕˢ → I → H.R}
    (h0 : ∀ i, f 0 i ≤ₐ[H.res G.v] 0)
    (step : ∀ t < n, ∀ i p, (∀ j, f t j ≤ p) → f (t+1) i ≤ₐ[H.res G.v] p)
    (t) (k : t ≤ n) (i)
    (lf : Legal f) :
    f t i ≤ₐ[H.res G.v] 0 := by
  have : Nonempty I := ⟨i⟩
  have p : 0 ≤ (t:ℝˢ) ∧ (t:ℝˢ) ≤ n := by (suffices q0 : ∀ (x16 : ℕ), ∀ {x17 : ℕ}, (x16 ≤ x17) → @And (@LE.le ℝ _ 0 (Nat.cast x16)) (@LE.le ℝ _ (Nat.cast x16) (Nat.cast x17)) from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                                               have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q23 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) =>
                                               have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℝ 0) :);
                                               have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                               have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast t) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast t) _ (fun i =>
                                               Nat.cast (q2 (q9.run i))) q11 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                               (hnatCast t) _ (fun i => Nat.cast (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i))
                                               (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q17 :);
                                               have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q4 (q9.run i))) q16 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                               ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q15 q20) (fun (q21 : ShelfModel.Sample) => q0 _ (q10 q21)) :); (Transfer.doneBase q9.stage _ q22 :) :);
                                               (Transfer.dischargeProof _ _ _ k _ q8 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                                             exact Transfer.doneClose _ _ q28); clear n descend_max m step t k; intro t n k); simp [k]
  obtain ⟨x,lx,max⟩ := time_max m lf
  have e := descendNat (lf := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (lf J) ‹Plot x_1›) (Plot.app (lx J) ‹Plot x_1›)) gh (
                           show G.Mod t by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Hy ℝ) := hnatCast t
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            let q6 := Tropic.Step.one q5
                                            have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                            have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2
                                              (hnatCast n)) }) 2 (hnatCast n) 7 rfl rfl
                                            have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2
                                              (hnatCast n)) }) 3 (Tropic.Op.sub q5 q2 (hnatCast n)) 7 rfl rfl
                                            have q12 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast n))) (Tropic.Op.leSub q5 q2 (hnatCast n)) (And.right p)
                                            have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2
                                              (hnatCast n)) }) 0 q6 7 rfl rfl
                                            have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2
                                              (hnatCast n)) }) 1 q2 7 rfl rfl
                                            have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2
                                              (hnatCast n)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                            have q27 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => have q16 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast t) q15 :); (Tropic.Step.cmp_z q5
                                              (Scale.v G) q2 q6 q1 q16 :) :); have q19 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast n)) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :);
                                              have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _
                                              (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q13 :); (Tropic.Lin.finish q5
                                              ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) true q2 true
                                              (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q14 0
                                              (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
                                              have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q21 m q20 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q5 _ _ _ q2 _
                                              (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q10 (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                              have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q24 q1 q8 _ q23 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                            exact Classical.byContradiction q27)) (fun a => f a (x a))
    (fun a l => step a (l.trans_le k) _ _ (max _ (l.le.trans k)))
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR H
   let q3 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
   let q4 := Tropic.Step.one q3
   let q5 := Max.max (f 0 (x 0) - 0) 0
   have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.res H (Scale.v G)) q4 q5) (@Iff.refl _) (h0 (x 0))
   let q8 := Max.max (f t i - 0) 0
   let q9 := Tropic.Step.zero q3
   let q10 := Tropic.Op.sub q3 q8 q9
   let q11 : (Tropic.Basis q3) := { base := 33, env := Tropic.fork q3 7 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => q8) fun h => q10)) (Tropic.fork q3 5 (Tropic.fork q3 4
                                      (fun h => f t i - 0) fun h => q9) (Tropic.fork q3 6 (fun h => f t i) fun h => Tropic.Op.sub q3 q8 (f t i - 0)))) (Tropic.fork q3 11 (Tropic.fork q3 9 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (f t i)
     (f t (x t))) fun h => f t (x t)) (Tropic.fork q3 10 (fun h => f t (x t) - f 0 (x 0)) fun h => f 0 (x 0))) (Tropic.fork q3 13 (Tropic.fork q3 12 (fun h => Tropic.Op.sub q3 (Max.max (f t (x t) - f 0 (x 0)) 0) (f t (x t) - f 0 (x 0)))
     fun h => Max.max (f t (x t) - f 0 (x 0)) 0) (Tropic.fork q3 14 (fun h => f 0 (x 0) - 0) fun h => Tropic.Op.sub q3 q5 (f 0 (x 0) - 0)))) }
   have q12 := Tropic.spot_intro q3 q11 4 (f t i - 0) 33 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q3 q11 5 q9 33 rfl rfl) _ _ (Tropic.spot_intro q3 q11 6 (f t i) 33 rfl rfl) (Tropic.Op.subRow q3 (f t i) q9)
   have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 q11 7 _ 33 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q3 q11 2 q8 33 rfl rfl) (Tropic.Op.subRow q3 q8 (f t i - 0))
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
   have q16 := Tropic.spot_intro q3 q11 8 (Tropic.Op.sub q3 (f t i) (f t (x t))) 33 rfl rfl
   have q17 := Tropic.spot_intro q3 q11 9 (f t (x t)) 33 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ (Tropic.spot_intro q3 q11 6 (f t i) 33 rfl rfl) (Tropic.Op.subRow q3 (f t i) (f t (x t)))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 q10 _ (@Tropic.spot_intro q3 q11 3 q10 33 rfl rfl) q9 _ (Tropic.spot_intro q3 q11 5 q9 33 rfl rfl) q8 _ (Tropic.spot_intro q3 q11 2 q8 33 rfl rfl)
     (@Tropic.Op.subRow q3 q8 q9))) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 10 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q3 q11 11 _ 33 rfl rfl) _ _ q17 (@Tropic.Op.subRow q3 _ _)) _ (@Tropic.Lin.rzNeg q3 q11 _
     (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 12 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q3 q11 10 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q3 q11 13 _ 33 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
   have q21 := Tropic.spot_intro q3 q11 14 (f 0 (x 0) - 0) 33 rfl rfl
   have q22 := Tropic.spot_intro q3 q11 11 (f 0 (x 0)) 33 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q3 q11 5 q9 33 rfl rfl) _ _ q22 (Tropic.Op.subRow q3 (f 0 (x 0)) q9)
   have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 15 _ 33 rfl rfl) _ _ q21 q5 _ (@Tropic.spot_intro q3 q11 0 q5 33 rfl rfl) (@Tropic.Op.subRow q3 q5 _)))
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q20 _ q24)
   have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R H) q9)
   have q27 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q3 q11 5 q9 33 rfl rfl) q26
   have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q25) (Tropic.Pack.spot (Nat.pow 33 5)) q27
   let q31 := Tropic.Step.two q3
   have q32 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 q10 _ (@Tropic.spot_intro q3 q11 3 q10 33 rfl rfl) q9 _ (Tropic.spot_intro q3 q11 5 q9 33 rfl rfl) q8 _
     (Tropic.spot_intro q3 q11 2 q8 33 rfl rfl) (@Tropic.Op.subRow q3 q8 q9)))
   have q33 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q3 q11 5 q9 33 rfl rfl) rfl
   have q45 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (f t i) (f t (x t)))) (Tropic.Op.leSub q3 (f t i) (f t (x t))) (max _ k i)
   have q53 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q3 q11 12 _ 33 rfl rfl) (@Tropic.Op.maxX q3 _ q9)
   have q56 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q3 q11 15 _ 33 rfl rfl) (Tropic.Op.maxX q3 (f 0 (x 0) - 0) q9)
   have q68 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))))) 33 rfl rfl
   have q70 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) (f t i) 0) => have q37 := (fun (q36 : ¬Tropic.Cmp q3 (Scale.res H (Scale.v G)) q4 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q40 := (fun (q30 : ¬Tropic.Cmp q3 q31 q8 q10) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q11 3 q10 33 rfl rfl) q30 :);
     have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 5)) q33 (Tropic.Pack.spot (Nat.pow 33 3)) q34 :); (Tropic.Lin.finish q3 q11 false q8 false (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q3 q11 2 q8 33 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) 0 (@Tropic.checked q3 q11 _ 33 rfl rfl) q38 :) :); have q42 := (fun (q29 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q8 (f t i - 0))) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38 (Tropic.Op.maxComp q3 (f t i - 0) q9 q29) :); have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
     (@Tropic.spot_intro q3 q11 7 _ 33 rfl rfl) q43 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))
     (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q16 q45) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q11 1 q4 33 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q8 33 rfl rfl) (Classical.byContradiction q37)
     (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.rootMark q3 (Scale.res H (Scale.v G))) :); have q51 := (fun (q47 : Tropic.Promo q3 true q10 (Max.max (f t (x t) - f 0 (x 0)) 0)) => have q49 := (Tropic.Mag.plus _ _ _ _ q48 _
     (@Tropic.Mag.plus q3 q11 _ _ (@Tropic.Mag.weak q3 q11 _ q31 q8 _ (Tropic.spot_intro q3 q11 2 q8 33 rfl rfl) q10 _ (Tropic.spot_intro q3 q11 3 q10 33 rfl rfl) (Classical.byContradiction q40) q38 (@Tropic.Mag.twoMark q3 _)) _
     (@Tropic.Mag.weak q3 q11 _ q31 q10 _ (Tropic.spot_intro q3 q11 3 q10 33 rfl rfl) _ _ (@Tropic.spot_intro q3 q11 13 _ 33 rfl rfl) (@Tropic.Step.promo_cmp q3 q10 _ _ q47) (@Tropic.Step.cmp_link q3 q31 q8 q10
     (Classical.byContradiction q40) q38) (@Tropic.Mag.twoMark q3 _))) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q11 13 _ 33 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q4 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e)
     (@Tropic.Step.cmp_link q3 q31 q10 _ (@Tropic.Step.promo_cmp q3 q10 _ _ q47) (@Tropic.Step.cmp_link q3 q31 q8 q10 (Classical.byContradiction q40) q38)) _ q49 (@Tropic.checked q3 q11 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :);
     have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q11 13 _ 33 rfl rfl) q51 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) q52 (Tropic.Pack.spot
     (Nat.pow 33 12)) q53 :); have q62 := (fun (q59 : Tropic.Good q3 true true q10) => have q60 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q3 (f t i - 0) q9) q59 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) q38 q60 :) :); have q64 := (fun (q7 : ¬Tropic.Promo q3 true q10 q5) => have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q11 0 q5 33 rfl rfl) q7 :);
     have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q55 (Tropic.Pack.spot (Nat.pow 33 15)) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q28 _ q46) _
     (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) :); (Tropic.Lin.finish q3 q11 true q10 true (Tropic.Pack.spot (Nat.pow 33 3)) (@Tropic.spot_intro q3 _ 3 q10 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot
     (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))))))) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.spot
     (Nat.pow 33 15))))) q58 0 (@Tropic.checked q3 q11 _ 33 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :); have q66 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38 :);
     have q67 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.plus q3 q11 _ _ (@Tropic.Mag.weak q3 q11 _ q31 q8 _ (Tropic.spot_intro q3 q11 2 q8 33 rfl rfl) q10 _ (Tropic.spot_intro q3 q11 3 q10 33 rfl rfl)
     (Classical.byContradiction q40) q38 (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q11 _ q31 q10 _ (Tropic.spot_intro q3 q11 3 q10 33 rfl rfl) q5 _ (Tropic.spot_intro q3 q11 0 q5 33 rfl rfl) q65 q66 (@Tropic.Mag.twoMark q3 _))) :);
     have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q11 0 q5 33 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q4 33 rfl rfl) q6 (Tropic.Step.cmp_link _ q31 _ _ q65 q66) _ q67 q68 :); (Tropic.Mag.finish _ _ q69 :)
   exact Classical.byContradiction q70)

theorem propagate (m : G.Mod n) {f : ℕˢ → I → G.R} {a r : G.R}
    (h0 : ∀ i, f 0 i ≤ a)
    (step : ∀ t < n, ∀ i p, (∀ j, f t j ≤ p) → f (t+1) i ≤ p + r)
    (t) (k : t ≤ n) (i)
    (lf : Legal f) :
    f t i ≤ a + G.res t * r := by
  -- legal cost via clamping n
  let c (z : ℕˢ) := (min z n : ℕˢ)
  have b z : 0 ≤ (c z:ℝˢ) ∧ (c z:ℝˢ) ≤ n := by unfold c; (suffices q0 : ∀ (x17 : ℕ), ∀ {x18 : ℕ}, @And (@LE.le ℝ _ 0 (Nat.cast (min x17 x18))) (@LE.le ℝ _ (Nat.cast (min x17 x18)) (Nat.cast x18)) from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             have q26 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                               (@Transfer.tr_std q1 ℝ 0) :); have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 z q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z _ q2
                                                               (@Transfer.Prog.models_empty q1) q3 :); have q22 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                               (fixed ℕ) _ n _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat z n) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                               (fixed ℕ) _ (min z n) _ (fun i => min (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast
                                                               (min z n)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min z n)) _ (fun i => Nat.cast (min (q2 i) (q4 i))) q6 q11 :);
                                                               have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min z n)) _ (fun i =>
                                                               Nat.cast (min (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4
                                                               (@Transfer.Prog.models_empty q1) q5 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q15 :);
                                                               have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q4 i)) q14 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                               ρ.1.2 ≤ ρ.2) _ _ q17 :); have q20 := (fun (q19 : ShelfModel.Sample) => @q0 (q2 q19) (q4 q19) :); have q21 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q13 q18) q20 :);
                                                               (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
                                                             exact Transfer.doneClose _ _ q26); clear n propagate m step k c z; intro z n); simp
  have cm z : G.Mod (c z) := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Hy ℝ) := hnatCast (c z)
                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                 let q6 := Tropic.Step.one q5
                                 have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                 have q10 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast n))) (Tropic.Op.leSub q5 q2 (hnatCast n)) (And.right (b z))
                                 have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) 3
                                   (Tropic.Op.sub q5 q2 (hnatCast n)) 7 rfl rfl
                                 have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) 2
                                   (hnatCast n) 7 rfl rfl
                                 have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2
                                   (hnatCast n)) }) 0 q6 7 rfl rfl
                                 have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2
                                   (hnatCast n)) }) 1 q2 7 rfl rfl
                                 have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) })
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                 have q27 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => have q16 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (c z)) q15 :); (Tropic.Step.cmp_z q5
                                   (Scale.v G) q2 q6 q1 q16 :) :); have q19 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast n)) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                   (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q10) :); have q14 := (Tropic.Lin.plus _ _ _ _ _
                                   (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                                   (@Tropic.Op.subRow q5 q2 _))) _ q13 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h =>
                                   Tropic.Op.sub q5 q2 (hnatCast n)) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 7 3))))) q14 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q5
                                   (Scale.v G) q2 q6 q1) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q21 m q20 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q5 _ _ _ q2 _
                                   (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q12 (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                   have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q24 q1 q8 _ q23 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                 exact Classical.byContradiction q27)
  have lc : Legal (fun z => G.res (c z)) := Scale.legal_res_of_mod (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
    ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto n J))))) cm
  have e := descend_max (lf := by exact fun I_1 => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Plot.app (lf J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                    (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Scale.legal_add J_1) (legal_auto a J_1)) (Plot.app (Plot.app (Scale.legal_mul J_1) (Plot.app (lc J_1) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (legal_auto r J_1)))) (le_refl G) m (f := fun z j => f z j - (a + G.res (c z)*r)) ?_ ?_ t k i
  · rw [show c t = t from min_eq_left k] at e
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := a + Scale.res G (hnatCast t) * r
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q7 := Tropic.Step.cost q4 (Scale.v G)
     let q8 := Tropic.Op.sub q4 (Scale.R.val (f t i)) (Scale.R.val a + Scale.R.val (Scale.res G (hnatCast t) * r))
     let q9 := @max (Obj.El (fixed ℝ)) _ (Scale.R.val (f t i - q2 - 0)) (@Scale.R.val G 0)
     let q10 := Scale.R.val (Scale.res G (Scale.v G))
     let q11 := @Tropic.Basis.mk q4 (nat_lit 11) (@Tropic.fork q4 (nat_lit 5) (@Tropic.fork q4 (nat_lit 2) (Tropic.fork q4 0 (fun h => 2) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Op.sub q4 2 (Scale.v G))) (@Tropic.fork q4 (nat_lit 3)
       (fun h => Scale.v G) (@Tropic.fork q4 (nat_lit 4) (fun h => q7) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val (f t i - q2)) (@Scale.R.val G 0))))) (@Tropic.fork q4 (nat_lit 8)
       (@Tropic.fork q4 (nat_lit 6) (fun h => Tropic.Step.zero q4) (@Tropic.fork q4 (nat_lit 7) (fun h => q8) (fun (h : ℕ) => @Tropic.Op.sub q4 q9 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val
       (f t i - q2)) (@Scale.R.val G 0))))) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q9) fun h => Scale.v G - q10) (Tropic.fork q4 11 (fun h => q10) fun h => Tropic.Step.cost q4 q10))))
     have q12 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q11 0 2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
     have q13 := Tropic.spot_intro q4 q11 2 (Tropic.Op.sub q4 2 (Scale.v G)) 11 rfl rfl
     have q14 := Tropic.spot_intro q4 q11 3 (Scale.v G) 11 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ (Tropic.spot_intro q4 q11 0 2 11 rfl rfl) (Tropic.Op.subRow q4 2 (Scale.v G))
     have q16 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q15)
     have q20 := fun (q18 : Tropic.Cmp q4 q10 q5 q9) => Iff.mp (@Iff.refl _) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q18)
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 6 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 7 q8 11 rfl rfl) (@Tropic.Op.subRow q4 q8 _)) _
       (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 8 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 5 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q4 q11 9 q9 11 rfl rfl) (@Tropic.Op.subRow q4 q9 _)))
     have q23 := Tropic.spot_intro q4 q11 6 (Tropic.Step.zero q4) 11 rfl rfl
     have q24 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
     have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q23 q24)
     have q27 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q11 8 _ 11 rfl rfl) (@Tropic.Op.maxX q4 _ _)
     let q36 := Scale.R.val q2
     let q39 := Tropic.Step.two q4
     have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl)
     have q50 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q49)
     have q53 := fun (q51 : Tropic.Good q4 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q51)
     have q61 := Tropic.spot_intro q4 q11 12 (Tropic.Step.cost q4 q10) 11 rfl rfl
     have q62 := Tropic.Mag.marked _ _ _ _ _ q61 (Tropic.Mag.rootMark q4 q10)
     have q65 := Tropic.spot_intro q4 q11 10 (Scale.v G - q10) 11 rfl rfl
     have q68 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q11 4 q7 11 rfl rfl) (Tropic.Mag.rootMark q4 (Scale.v G))
     have q71 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q49
     have q92 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v G))) (Tropic.Op.leSub q4 2 (Scale.v G)) (Scale.two_le G)
     have q95 := fun (q1 : ¬f t i ≤ q2) => have q31 := (fun (q29 : Tropic.Good q4 true true q8) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) q29)) :); have q33 := (fun (q21 : ¬Tropic.Promo q4 true q8 q9) =>
       have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 9 q9 11 rfl rfl) q21 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q26 (Tropic.Pack.spot (Nat.pow 11 8)) q27 :);
       (Tropic.Lin.finish q4 q11 true q8 true (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q4 q11 7 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.spot (Nat.pow 11 8))))
       (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q4 q11 _ 11 rfl rfl) q31 :) :); have q34 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33) :); have q38 := (fun (q35 : Tropic.Good q4 false false q8) =>
       have q37 := (@Iff.mpr (Scale.R.val (f t i) ≤ q36) (Tropic.Good q4 true true q8) (@Tropic.Op.leSub q4 _ _) (Tropic.Step.of_zero _ _ true q35) :); (q1 (Iff.mpr (@RTrop.le G (f t i) q2) q37) :) :); have q44 := (fun (q41 : Scale.R.val
       (f t i) = q36) => have q42 := (@Iff.mp (Scale.R.val (f t i) = q36) (Tropic.Good q4 false false q8) (@Tropic.Op.eqSub q4 _ _) q41 :); have q43 := (@Iff.mpr (Scale.R.val (f t i) ≤ q36) (Tropic.Good q4 true true q8)
       (@Tropic.Op.leSub q4 _ _) (Tropic.Step.of_zero _ _ true q42) :); (q1 (Iff.mpr (@RTrop.le G (f t i) q2) q43) :) :); have q45 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (f t i) q2) (Iff.mpr (@Iff.refl _) q44) :); have q47 := (fun
       (q40 : ¬Tropic.Cmp q4 (Scale.v G) q5 q8) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (Scale.R.val (f t i) - q36)) (@Iff.refl _) q45 (@Iff.mpr _ _ (@Iff.refl _) q40) :); have q57 := (Tropic.Mag.weak _ _ _ q39 _ _
       (Tropic.spot_intro q4 q11 7 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 9 q9 11 rfl rfl) q34 q38 (Tropic.Mag.twoMark q4 q10) :); have q59 := (fun (q48 : Tropic.Cmp q4 q39 q7 q5) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q11 4 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) q48 q53 (Tropic.Mag.twoMark q4 q10) :); have q55 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 4 q7 11 rfl rfl) _
       (Tropic.Mag.plus _ _ _ _ q50 _ q54) (@Tropic.checked q4 q11 _ 11 rfl rfl) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 7 q8 11 rfl rfl)
       (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q20) q55 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 9 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) q20
       (Tropic.Step.cmp_link _ q39 _ _ q34 q38) _ (Tropic.Mag.plus _ _ _ _ q56 _ q57) (@Tropic.checked q4 q11 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Mag.weak _ _ _ q39 _ _
       (Tropic.spot_intro q4 q11 4 q7 11 rfl rfl) _ _ q14 (Tropic.Step.cost_ub _ _ q59) q53 (Tropic.Mag.twoMark q4 q10) :); have q91 := (fun (q17 : Tropic.Promo q4 true q5 (Scale.v G)) => have q69 := (Tropic.Step.cmp_link _ q39 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q17) (Tropic.Step.cmp_z _ _ _ _ q20) :); have q70 := (Tropic.Mag.weak _ _ _ q39 _ _ q14 _ _ (Tropic.spot_intro q4 q11 4 q7 11 rfl rfl) (Tropic.Step.cost_lb q4 (Scale.v G)) q69 (Tropic.Mag.twoMark q4
       (Scale.v G)) :); have q72 := (Tropic.Mag.plus _ _ _ _ q68 _ q70 :); have q74 := (fun (q67 : ¬Tropic.Cmp q4 (Scale.v G) (Scale.v G) q5) => have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) _ _ q14 q67 (Tropic.Step.cmp_z _ _ _ _ q20) _ (Tropic.Mag.plus _ _ _ _ q71 _ q72) (@Tropic.checked q4 q11 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :) :);
       have q75 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (Scale.v G)) (Classical.byContradiction q74) :); have q76 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (Scale.v G - q10)) (@Iff.refl _) q75 :); have q79 := (fun
       (q66 : Tropic.Promo q4 true (Scale.v G) (Scale.v G - q10)) => have q77 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q66) q69 :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ q65 _ _
       (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) q76 q77 _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.ofUnit q4 q11 _ _ (Tropic.Mag.negUnit _ _ _ q49)) _ (@Tropic.Mag.scaleLB q4 q11 _ _ _
       (Tropic.spot_intro q4 q11 4 q7 11 rfl rfl))) _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ q39 q7 _ (Tropic.spot_intro q4 q11 4 q7 11 rfl rfl) _ _ q14 (Tropic.Step.cost_ub _ _ q59) q53 (Tropic.Mag.twoMark q4
       (Scale.v G))) _ (@Tropic.Mag.weak q4 q11 _ q39 _ _ q14 _ _ q65 (Tropic.Step.promo_cmp _ _ _ _ q66) q69 (Tropic.Mag.twoMark q4 (Scale.v G))))) (@Tropic.checked q4 q11 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :);
       have q83 := (fun (q63 : ¬Tropic.Cmp q4 q39 (Scale.v G) q10) => have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q11 11 q10 11 rfl rfl) q63 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 11))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q65 q79) :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ _ _
       (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 10 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q4 q11 11 q10 11 rfl rfl) _ _ q14 (@Tropic.Op.subRow q4 _ q10))) _ q80 :); (Tropic.Lin.finish q4 q11 true (Scale.v G) true
       (Tropic.Pack.spot (Nat.pow 11 3)) q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) q81 0 (@Tropic.checked q4 q11 _ 11 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q17) :) :);
       have q84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83) q69 :); have q85 := (Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q4 q11 11 q10 11 rfl rfl) _ _ q61 (Tropic.Step.cost_lb q4 q10) q84
       (Tropic.Mag.twoMark q4 q10) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q11 11 q10 11 rfl rfl) (Classical.byContradiction q83) q69 (Tropic.Mag.twoMark q4 q10) :); have q87 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q60 _ q62) _ (Tropic.Mag.plus _ _ _ _ q85 _ q86) :); have q88 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 4 q7 11 rfl rfl) _ q87 (@Tropic.checked q4 q11 _ 11 rfl rfl) :);
       have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 7 q8 11 rfl rfl) (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q20) q88 :);
       have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 9 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) q20 (Tropic.Step.cmp_link _ q39 _ _ q34 q38) _ (Tropic.Mag.plus _ _ _ _ q89 _ q57)
       (@Tropic.checked q4 q11 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q91) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q13 q92) :); (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q93) 1 (@Tropic.checked q4 q11 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
     exact Classical.byContradiction q95)
  · intro j
    rw [show c 0 = 0 by unfold c; (suffices q0 : ∀ {x20 : ℕ}, @Eq ℕ (@min ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x20) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat 0 n) _
                                        (@Transfer.Prog.models_push q1 _ _ _ _ n _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
                                        have q5 := (Transfer.tr_eq _ _ _ _ _ _ q4 (@Transfer.tr_std q1 ℕ 0) :); have q7 := (Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => @q0 (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q8 :)
                                      exact Transfer.doneClose _ _ q10); clear n propagate m step k c b cm lc; intro n); simp]
    simp; (set_option backward.isDefEq.respectTransparency false in
           have q2 := @Scale.instIsStrictOrderedRingR G
           let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
           let q4 := f 0 j - a - 0
           let q5 := Tropic.Step.zero q3
           let q6 := max q4 0
           let q7 := Tropic.Op.sub q3 q6 q5
           let q8 : (Tropic.Basis q3) := { base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => q5) fun h => f 0 j - a)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q6 q4) (Tropic.fork q3 4
             (fun h => q6) fun h => q7)) }
           have q9 := Tropic.spot_intro q3 q8 3 (Tropic.Op.sub q3 q6 q4) 15 rfl rfl
           have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 0 q4 15 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q6 15 rfl rfl) (Tropic.Op.subRow q3 q6 q4)
           have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 5 q7 15 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q6 15 rfl rfl) (Tropic.Op.subRow q3 q6 q5)
           have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
           have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 0 q4 15 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 (f 0 j - a) 15 rfl rfl) (Tropic.Op.subRow q3 (f 0 j - a) q5)
           have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q12
           have q15 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q5)
           have q16 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 1 q5 15 rfl rfl) q15
           have q17 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q16 2
           have q18 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q14) _ q17
           have q19 := @Iff.mp _ (Tropic.Good q3 true true (f 0 j - a)) (Tropic.Op.leSub q3 (f 0 j) a) (h0 j)
           have q20 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 2 (f 0 j - a) 15 rfl rfl) q19
           let q24 := Tropic.Step.one q3
           have q28 := fun (q26 : Tropic.Good q3 false false q24) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q26)
           have q30 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q3 q8 1 q5 15 rfl rfl) rfl
           have q34 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 1))) 15 rfl rfl
           have q46 := fun (q1 : ¬AlmostLE (Scale.res G (Scale.v G)) (f 0 j - a) 0) => have q25 := (fun (q23 : ¬Tropic.Cmp q3 (Scale.res G (Scale.v G)) q24 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :);
             have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q28 :); have q36 := (fun (q22 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q6 q7) => have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _
             (Tropic.spot_intro q3 q8 5 q7 15 rfl rfl) q22 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q30 (Tropic.Pack.spot (Nat.pow 15 5)) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _
             (@Tropic.Lin.ofZero q3 q8 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q32 :); (Tropic.Lin.finish q3 q8 false q6 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q3 q8 4 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
             (Tropic.Pack.spot (Nat.pow 15 5)))) q33 0 q34 q29 :) :); have q38 := (fun (q21 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q6 q4)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q29
             (Tropic.Op.maxComp q3 q4 q5 q21) :); have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q20 (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q39) :); have q44 := (fun (q41 : Tropic.Good q3 true true q7) => have q42 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q3 q4 q5) q41 :);
             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q29 q42 :) :); (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro _ _ 5 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                             (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.times
                                                                                             (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q40) 0 (@Tropic.checked q3 q8 _ 15 rfl rfl) q44 :)
           exact Classical.byContradiction q46)
  · intro z l j p hp
    have h := step z l j _ (fun k => sub_le_iff_le_add.mp (hp k))
    have cc : c (z+1) = c z + 1 := by unfold c; (suffices q0 : ∀ (x25 : ℕ), ∀ {x26 : ℕ}, (x25 < x26) → @Eq ℕ (@min ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x25 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x26) (@HAdd.hAdd ℕ ℕ ℕ _ (min x25 x26) (@OfNat.ofNat ℕ
                                                   (nat_lit 1) One.toOfNat1)) from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 z q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z _ q2
                                                      (@Transfer.Prog.models_empty q1) q3 :); have q25 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                      (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q24 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2
                                                      (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                      have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (@instAddHy._proof_1 ℕ instAddNat z 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (z + 1) _ (fun i => q2 (q9.run i) + 1)
                                                      (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
                                                      have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat (z + 1) n) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4
                                                      (q9.run i)) q11 (Rep.reidx q5 q9) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat z n) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                      (fixed ℕ) _ (min z n) _ (fun i => min (q2 (q9.run i)) (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                      (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q9.stage ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (min z n) 1) _ q20 :);
                                                      have q23 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q16 q21) (fun (q22 : ShelfModel.Sample) => q0 _ (q10 q22)) :); (Transfer.doneBase q9.stage _ q23 :) :);
                                                      (Transfer.dischargeProof _ _ _ l _ q8 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
                                                    exact Transfer.doneClose _ _ q29); clear n propagate m step k c b cm lc z l hp h; intro z n l); omega
    rw [cc, hnatCast_add, hnatCast_one, Scale.res_add (cm z) G.mod_one, Scale.res_one, add_mul, one_mul]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := f (z + 1) j - (a + (Scale.res G (hnatCast (c z)) * r + r))
     have q3 := @Scale.instIsStrictOrderedRingR G
     let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
     let q5 := q2 - p
     let q6 := max q5 0
     let q7 := Tropic.Op.sub q4 q6 (Tropic.Step.zero q4)
     let q8 : (Tropic.Basis q4) := { base := 35, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.res G (hnatCast (c z)) * r) fun h => r) (Tropic.fork q4 2 (fun h => Scale.res G (hnatCast
                                       (c z)) * r + r) fun h => a)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => a + (Scale.res G (hnatCast (c z)) * r + r)) fun h => q2) (Tropic.fork q4 6 (fun h => f (z + 1) j) fun h => q5)))
                                       (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => p) fun h => Tropic.Op.sub q4 q6 q5) (Tropic.fork q4 10 (fun h => q6) fun h => q7)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h =>
       Tropic.Step.zero q4) fun h => a + Scale.res G (hnatCast (c z)) * r) (Tropic.fork q4 14 (fun h => p + (a + Scale.res G (hnatCast (c z)) * r)) (Tropic.fork q4 15 (fun h => p + (a + Scale.res G (hnatCast (c z)) * r) + r) fun h =>
       Tropic.Op.sub q4 (f (z + 1) j) (p + (a + Scale.res G (hnatCast (c z)) * r) + r))))) }
     have q9 := Tropic.spot_intro q4 q8 0 (Scale.res G (hnatCast (c z)) * r) 35 rfl rfl
     have q10 := Tropic.spot_intro q4 q8 2 (Scale.res G (hnatCast (c z)) * r + r) 35 rfl rfl
     have q11 := @Eq.refl (Scale.R G) (Scale.res G (hnatCast (c z)) * r + r)
     have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q4 q8 1 r 35 rfl rfl) _ _ q10 q11
     have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q8 a _ (@Tropic.spot_intro q4 q8 3 a 35 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q4 q8 4 _ 35 rfl rfl) rfl)
     have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
     have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q5 _ (@Tropic.spot_intro q4 q8 7 q5 35 rfl rfl) p _ (@Tropic.spot_intro q4 q8 8 p 35 rfl rfl) q2 _ (@Tropic.spot_intro q4 q8 5 q2 35 rfl rfl)
       (@Tropic.Op.subRow q4 q2 p))) _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 9 _ 35 rfl rfl) q5 _ (@Tropic.spot_intro q4 q8 7 q5 35 rfl rfl) q6 _ (@Tropic.spot_intro q4 q8 10 q6 35 rfl rfl) (@Tropic.Op.subRow q4 q6 q5))
     have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q2 _ (@Tropic.spot_intro q4 q8 5 q2 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 4 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 6 _ 35 rfl rfl)
       (@Tropic.Op.subRow q4 _ _))) _ q15
     have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q7 _ (@Tropic.spot_intro q4 q8 11 q7 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 12 _ 35 rfl rfl) q6 _ (@Tropic.spot_intro q4 q8 10 q6 35 rfl rfl)
       (@Tropic.Op.subRow q4 q6 _))) _ (@Tropic.Lin.radd q4 q8 a _ (@Tropic.spot_intro q4 q8 3 a 35 rfl rfl) _ _ q9 _ _ (@Tropic.spot_intro q4 q8 13 _ 35 rfl rfl) rfl)
     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q8 p _ (@Tropic.spot_intro q4 q8 8 p 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 14 _ 35 rfl rfl) rfl) _ (@Tropic.Lin.rzPlus q4 q8 _
       (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 14 _ 35 rfl rfl) r _ (Tropic.spot_intro q4 q8 1 r 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 15 _ 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q8 _ _
       (@Tropic.spot_intro q4 q8 16 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 6 _ 35 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
     have q20 := Tropic.spot_intro q4 q8 12 (Tropic.Step.zero q4) 35 rfl rfl
     have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q4))
     have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q19) (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q20 q21)
     have q25 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q7 _ (@Tropic.spot_intro q4 q8 11 q7 35 rfl rfl) _ _ q20 q6 _ (Tropic.spot_intro q4 q8 10 q6 35 rfl rfl) (@Tropic.Op.subRow q4 q6 _)))
     have q27 := Tropic.Lin.ofGood _ _ false q6 false _ _ q20 rfl
     let q30 := Tropic.Step.one q4
     have q34 := fun (q32 : Tropic.Good q4 false false q30) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q32)
     have q43 := Tropic.spot_intro q4 q8 16 (Tropic.Op.sub q4 (f (z + 1) j) (p + (a + Scale.res G (hnatCast (c z)) * r) + r)) 35 rfl rfl
     have q44 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (f (z + 1) j) (p + (a + Scale.res G (hnatCast (c z)) * r) + r))) (@Tropic.Op.leSub q4 _ _) h
     have q51 := fun (q1 : ¬AlmostLE (Scale.res G (Scale.v G)) q2 p) => have q31 := (fun (q29 : ¬Tropic.Cmp q4 (Scale.res G (Scale.v G)) q30 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q31) q34 :); have q37 := (fun (q24 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q7) => have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q8 11 q7 35 rfl rfl) q24 :);
       have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q27 (Tropic.Pack.spot (Nat.pow 35 11)) q26 :); (Tropic.Lin.finish q4 q8 false q6 false (Tropic.Pack.spot (Nat.pow 35 10))
       (Tropic.spot_intro q4 q8 10 q6 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q4 q8 _ 35 rfl rfl) q35 :) :); have q40 := (fun
       (q23 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) => have q38 := (Tropic.Op.maxComp q4 q5 (Tropic.Step.zero q4) q23 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q38 :) :);
       have q41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q4 q8 9 _ 35 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 9))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q43 q44) :); have q49 := (fun (q46 : Tropic.Good q4 true true q7) =>
       have q47 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q4 q5 (Tropic.Step.zero q4)) q46 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q47 :) :);
       (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 35 11)) (@Tropic.spot_intro _ _ 11 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5))
          (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14))
          (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 35 6)))))))) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))))
          (Tropic.Lin.plus _ _ _ _ _ q22 _ q45) 0 (@Tropic.checked q4 q8 _ 35 rfl rfl) q49 :)
     exact Classical.byContradiction q51)

end OAI.NumberTheory.RankCircuits.XTR
