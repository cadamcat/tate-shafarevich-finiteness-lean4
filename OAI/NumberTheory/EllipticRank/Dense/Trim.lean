-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Dense.Rig
public import OAI.NumberTheory.RankCircuits.NSA.Pouch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

variable {g G : Scale} {k : ℕˢ}

namespace Rigging

lemma log_nmod (h : g.Mod k) : g.Mod (hlog k) := by
  have : 0 ≤ hlog k ∧ hlog k ≤ k := by
    (suffices q0 : ∀ {k : ℕ}, 0 ≤ Real.log (Nat.cast k) ∧ Real.log (Nat.cast k) ≤ Nat.cast k from (by
        set_option backward.isDefEq.respectTransparency false in
        have q18 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q16 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast k) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast k)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (hnatCast k)) _ (fun i => Real.log (Nat.cast (q2 i))) q4 q8 :);
          have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (hnatCast k)) _ (fun i => Real.log (Nat.cast (q2 i)))
          (@Transfer.Prog.models_empty q1) q8 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast k) _ (fun i => Nat.cast (q2 i)) q11 q6 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q10 q13) (fun (q14 : ShelfModel.Sample) => @q0 (q2 q14)) :); (Transfer.doneBase q1 _ q15 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
        exact Transfer.doneClose _ _ q18); clear k log_nmod h; intro k)
    cases k
    · simp
    exact ⟨Real.log_nonneg (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) ‹ℕ›]),
      Real.log_le_self (by positivity)⟩
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := hlog (hnatCast k)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) fun h => Tropic.Op.sub q5 q2 (hnatCast k)) }) 2 (hnatCast k) 7 rfl rfl
   have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) fun h => Tropic.Op.sub q5 q2 (hnatCast k)) }) 3 (Tropic.Op.sub q5 q2
     (hnatCast k)) 7 rfl rfl
   have q12 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast k))) (Tropic.Op.leSub q5 q2 (hnatCast k)) (And.right this)
   have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) fun h => Tropic.Op.sub q5 q2 (hnatCast k)) }) 0 q6 7 rfl rfl
   have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) fun h => Tropic.Op.sub q5 q2 (hnatCast k)) }) 1 q2 7 rfl rfl
   have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) fun h => Tropic.Op.sub q5 q2 (hnatCast k)) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q27 := fun (q1 : ¬Scale.Mod g q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1 (Tropic.Step.sign_zero q5 q2 (And.left this) q15) :); have q19 := (fun (q9 : ¬Tropic.Cmp q5
     (Tropic.Step.two q5) q2 (hnatCast k)) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _
     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q13 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) fun h =>
     Tropic.Op.sub q5 q2 (hnatCast k)) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
     (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q14 0
     (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q21 h q20
     (Tropic.Mag.rootMark q5 (Scale.v g)) :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q10 (Classical.byContradiction q19) (Tropic.Step.cmp_z q5
     (Scale.v g) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q24 q1 q8 _ q23 q25 :); (Tropic.Mag.finish _ _ q26 :)
   exact Classical.byContradiction q27)

open Runner

/-- Scalar/branch descent path budget by Pocket. -/
lemma polar [g.Pocket] (s : g ≤ G) (m : g.Mod k) : Polar.Ready G k where
  mod := by (set_option backward.isDefEq.respectTransparency false in
             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
             let q4 := Tropic.Step.one q3
             let q7 := Tropic.Step.cost q3 (Scale.v g)
             have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             have q9 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2)
               fun h => Tropic.Op.sub q3 2 (Scale.v g))) }) 1 q4 11 rfl rfl
             have q10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q9)
             have q12 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 _ _ (@Tropic.Lin.rscale q3 _ _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) q4 _ q9 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 _ _ _
               (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
             have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2)
               fun h => Tropic.Op.sub q3 2 (Scale.v g))) }) 2 (Scale.v g) 11 rfl rfl
             have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2)
               fun h => Tropic.Op.sub q3 2 (Scale.v g))) }) 5 (Tropic.Op.sub q3 2 (Scale.v g)) 11 rfl rfl
             have q15 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v g))) (Tropic.Op.leSub q3 2 (Scale.v g)) (Scale.two_le g)
             have q18 := fun (q11 : ¬Tropic.Promo q3 true q4 (Scale.v g)) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q11) (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 q15) :);
               (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2) fun h =>
                  Tropic.Op.sub q3 2 (Scale.v g))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap
                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q16) 1 (@Tropic.checked q3 _ _ 11 rfl rfl)
                  (Tropic.Step.pos_one q3) :)
             have q19 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18)
             let q20 := Tropic.Step.two q3
             have q25 := fun (q23 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q23)
             have q27 := Tropic.Mag.ofUnit q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2)
               fun h => Tropic.Op.sub q3 2 (Scale.v g))) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q10
             have q35 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2)
               fun h => Tropic.Op.sub q3 2 (Scale.v g))) }) 3 (hnatCast k) 11 rfl rfl
             have q36 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2)
               fun h => Tropic.Op.sub q3 2 (Scale.v g))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
             have q38 := fun (q1 : ¬Scale.Mod G (hnatCast k)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (hnatCast k) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (Scale.v g) (hnatCast k) q4 m q5 :);
               have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ q9 s (Tropic.Step.cmp_link _ q20 _ _ q19 q6) (Tropic.Mag.rootMark q3 (Scale.v G)) :); have q31 := (fun (q22 : Tropic.Cmp q3 q20 q7 q4) =>
               have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ _ q9 q22 q25 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q28 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _
               (Tropic.Mag.plus _ _ _ _ q27 _ q26) (@Tropic.checked q3 _ _ 11 rfl rfl) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q9 m q5 q28 :);
               have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) q1 q6 _ q29 (@Tropic.checked q3 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Mag.weak _ _ _ q20 _ _
               (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ _ q13 (Tropic.Step.cost_ub _ _ q31) q25 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q33 := (Tropic.Mag.plus _ _ _ _ q21 _ q32 :); have q34 := (Tropic.Mag.forceMark _ _ _ _ _
               (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q27 _ q33) (@Tropic.checked q3 _ _ 11 rfl rfl) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q35 q1 q6 _
               (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ q9 m q5 q34) q36 :); (Tropic.Mag.finish _ _ q37 :)
             exact Classical.byContradiction q38)
  cost := by
    have := Scale.small_hFin m
    apply g.pocket_fun; rw [hcard_hFin]; apply log_nmod
    unfold Polar.samples; push_cast; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (Hy ℝ) := 4 * hnatCast k + 4
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := Tropic.Step.one q5
                                      have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                      let q10 := Tropic.Step.two q5
                                      have q11 := Tropic.Op.scaleMul q5 4 (hnatCast k) (4 * hnatCast k) 1 4 rfl (Tropic.Op.castRow q5 4)
                                      have q12 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) (Tropic.fork q5 3 (fun h => 4) fun h =>
                                        4 * hnatCast k)) }) 4 (4 * hnatCast k) 23 rfl rfl
                                      have q13 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) (Tropic.fork q5 3 (fun h => 4) fun h =>
                                        4 * hnatCast k)) }) 2 (hnatCast k) 23 rfl rfl
                                      have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q11)
                                      have q15 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.radd q5 _ _ _ q12 _ _ (@Tropic.spot_intro q5 _ 3 _ 23 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 23 rfl rfl) rfl)
                                      have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 23 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 23 rfl rfl) 1 4
                                        (@Tropic.Op.castRow q5 4))) _ q15
                                      have q18 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) (Tropic.fork q5 3 (fun h => 4) fun h =>
                                        4 * hnatCast k)) }) 0 q6 23 rfl rfl
                                      have q19 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) (Tropic.fork q5 3 (fun h => 4) fun h =>
                                        4 * hnatCast k)) }) 1 q2 23 rfl rfl
                                      have q21 := Tropic.checked q5 ({ base := 23, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) (Tropic.fork q5 3 (fun h => 4) fun h =>
                                        4 * hnatCast k)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 23 rfl rfl
                                      have q32 := Tropic.checked q5 ({ base := 23, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) (Tropic.fork q5 3 (fun h => 4) fun h =>
                                        4 * hnatCast k)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) 23 rfl rfl
                                      have q34 := fun (q1 : ¬Scale.Mod g q2) => have q23 := (fun (q17 : Tropic.Cmp q5 q10 q2 q6) => have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q18 q17 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1)
                                        (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q19 q1 q8 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :) :); have q24 := (Tropic.Lin.times _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q18 q23) 4 :); have q28 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast k)) =>
                                        have q25 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q13 q9) 4 :); have q26 := (Tropic.Lin.plus _ _ _ _ _
                                        (Tropic.Lin.ofZero _ _ false q2 _ q16) _ (Tropic.Lin.plus _ _ _ _ _ q24 _ q25) :); (Tropic.Lin.finish q5
                                        ({ base := 23, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) (Tropic.fork q5 3 (fun h => 4) fun h => 4 * hnatCast k)) }) false q2 true
                                        (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro q5 _ 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 23 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 23 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 4) (Tropic.Pack.times (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 23 2))) 4))) q26 0 (@Tropic.checked q5 _ _ 23 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q28) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q18 m q29 (Tropic.Mag.rootMark q5 (Scale.v g)) :);
                                        have q31 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q19 _ _ q13 (Classical.byContradiction q28) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (Tropic.Mag.twoMark q5
                                        (Scale.v g))) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q19 q1 q8 _ q31 q32 :); (Tropic.Mag.finish _ _ q33 :)
                                      exact Classical.byContradiction q34)

/-- Matrix descent path budget by Pocket. -/
lemma runner [g.Pocket] (s : g ≤ G) (m : g.Mod k) : Runner.Ready G k where
  mod := by (set_option backward.isDefEq.respectTransparency false in
             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
             let q4 := Tropic.Step.one q3
             let q7 := Tropic.Step.cost q3 (Scale.v g)
             have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             have q9 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2)
               fun h => Tropic.Op.sub q3 2 (Scale.v g))) }) 1 q4 11 rfl rfl
             have q10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q9)
             have q12 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 _ _ (@Tropic.Lin.rscale q3 _ _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) q4 _ q9 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 _ _ _
               (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
             have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2)
               fun h => Tropic.Op.sub q3 2 (Scale.v g))) }) 2 (Scale.v g) 11 rfl rfl
             have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2)
               fun h => Tropic.Op.sub q3 2 (Scale.v g))) }) 5 (Tropic.Op.sub q3 2 (Scale.v g)) 11 rfl rfl
             have q15 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v g))) (Tropic.Op.leSub q3 2 (Scale.v g)) (Scale.two_le g)
             have q18 := fun (q11 : ¬Tropic.Promo q3 true q4 (Scale.v g)) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q11) (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 q15) :);
               (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2) fun h =>
                  Tropic.Op.sub q3 2 (Scale.v g))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap
                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q16) 1 (@Tropic.checked q3 _ _ 11 rfl rfl)
                  (Tropic.Step.pos_one q3) :)
             have q19 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18)
             let q20 := Tropic.Step.two q3
             have q25 := fun (q23 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q23)
             have q27 := Tropic.Mag.ofUnit q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2)
               fun h => Tropic.Op.sub q3 2 (Scale.v g))) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q10
             have q35 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2)
               fun h => Tropic.Op.sub q3 2 (Scale.v g))) }) 3 (hnatCast k) 11 rfl rfl
             have q36 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast k) (Tropic.fork q3 4 (fun h => 2)
               fun h => Tropic.Op.sub q3 2 (Scale.v g))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
             have q38 := fun (q1 : ¬Scale.Mod G (hnatCast k)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (hnatCast k) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (Scale.v g) (hnatCast k) q4 m q5 :);
               have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ q9 s (Tropic.Step.cmp_link _ q20 _ _ q19 q6) (Tropic.Mag.rootMark q3 (Scale.v G)) :); have q31 := (fun (q22 : Tropic.Cmp q3 q20 q7 q4) =>
               have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ _ q9 q22 q25 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q28 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _
               (Tropic.Mag.plus _ _ _ _ q27 _ q26) (@Tropic.checked q3 _ _ 11 rfl rfl) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q9 m q5 q28 :);
               have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) q1 q6 _ q29 (@Tropic.checked q3 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Mag.weak _ _ _ q20 _ _
               (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ _ q13 (Tropic.Step.cost_ub _ _ q31) q25 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q33 := (Tropic.Mag.plus _ _ _ _ q21 _ q32 :); have q34 := (Tropic.Mag.forceMark _ _ _ _ _
               (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q27 _ q33) (@Tropic.checked q3 _ _ 11 rfl rfl) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q35 q1 q6 _
               (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ q9 m q5 q34) q36 :); (Tropic.Mag.finish _ _ q37 :)
             exact Classical.byContradiction q38)
  cost := by
    have m0 : g.Mod (steps k) ∧ g.Mod (width k) ∧ g.Mod (shots k) := by
      unfold steps budget shots width Runner.base; push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 : (Hy ℝ) := hnatCast k
                                                               let q3 := 100 * (q2 + 1) * 2
                                                               let q4 := q2 * q3
                                                               let q5 := q4 + 100 * (q2 + 1)
                                                               let q6 := q3 * q3
                                                               have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                               let q10 := Tropic.Step.one q9
                                                               have q14 := fun (q12 : Tropic.Good q9 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                                               let q15 : (Tropic.Basis q9) := { base := 1207, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => q6) (Tropic.fork q9 2 (fun h => q3) fun h =>
                                                                                                  q2)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q2 + 1) fun h => 100 * (q2 + 1)) (Tropic.fork q9 6 (fun h => q5) fun h => q4)) }
                                                               have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl)
                                                               have q17 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q16)
                                                               let q19 := Tropic.Step.two q9
                                                               have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q9 q15 _ _ (@Tropic.spot_intro q9 q15 5 _ 1207 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 4 _ 1207 rfl rfl) 1 100
                                                                 (@Tropic.Op.scaleMul q9 _ _ _ 1 100 rfl (@Tropic.Op.castRow q9 100)))
                                                               have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (@Tropic.Lin.radd q9 q15 q4 _ (Tropic.spot_intro q9 q15 7 q4 1207 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 5 _ 1207 rfl rfl) q5 _
                                                                 (Tropic.spot_intro q9 q15 6 q5 1207 rfl rfl) rfl)
                                                               have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q15 _ (@Tropic.Lin.radd q9 q15 q2 _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) q10 _
                                                                 (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 4 _ 1207 rfl rfl) rfl) 100) _ q21
                                                               have q25 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 q2 _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) q10 _
                                                                 (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 4 _ 1207 rfl rfl) rfl)) 100
                                                               have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q9 q15 _ _ (@Tropic.spot_intro q9 q15 5 _ 1207 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 4 _ 1207 rfl rfl) 1 100
                                                                 (@Tropic.Op.scaleMul q9 _ _ _ 1 100 rfl (@Tropic.Op.castRow q9 100))) _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 q4 _
                                                                 (Tropic.spot_intro q9 q15 7 q4 1207 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 5 _ 1207 rfl rfl) q5 _ (Tropic.spot_intro q9 q15 6 q5 1207 rfl rfl) rfl))
                                                               have q27 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
                                                               have q28 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) (trop_hnatCast k)
                                                               have q29 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1207 3)) q28 100
                                                               have q32 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 q2 _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) q10 _
                                                                 (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 4 _ 1207 rfl rfl) rfl)) 200
                                                               have q33 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale q9 q15 _ _ (@Tropic.spot_intro q9 q15 5 _ 1207 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 4 _ 1207 rfl rfl) 1 100
                                                                 (@Tropic.Op.scaleMul q9 _ _ _ 1 100 rfl (@Tropic.Op.castRow q9 100))) 2
                                                               have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rscale q9 q15 q3 _ (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 5 _ 1207 rfl rfl) 1 2
                                                                 (@Tropic.Op.scaleMul q9 _ _ q3 1 2 (@Tropic.Op.flipMul q9 _ _ q3 rfl) (@Tropic.Op.castRow q9 2)))
                                                               have q35 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q34)
                                                               have q36 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1207 3)) q28 200
                                                               have q40 := fun (q31 : ¬Tropic.Promo q9 true q10 q3) => have q37 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) q31 :);
                                                                 have q38 := (Tropic.Lin.plus _ _ _ _ _ q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 2))) q37 :);
                                                                 (Tropic.Lin.finish q9 q15 true q10 true (Tropic.Pack.spot (Nat.pow 1207 0)) (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 3)) (Tropic.Pack.spot (Nat.pow 1207 0))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 1207 4))))) 200) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 5)) 1)
                                                                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 4)) 100))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 2)) 1)
                                                                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 5)) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 3)) 200)
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 2))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 199 (@Tropic.checked q9 q15 _ 1207 rfl rfl) (Tropic.Step.pos_one q9) :)
                                                               have q42 := fun (q30 : ¬Tropic.Good q9 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q40) (Tropic.Step.sign_cover _ _ q30)
                                                               have q43 := Tropic.Step.prod_sign q9 q2 q3 q4 rfl false false (trop_hnatCast k) (Classical.byContradiction q42)
                                                               have q44 := Tropic.Lin.ofGood _ _ _ q10 false _ _ (Tropic.spot_intro q9 q15 7 q4 1207 rfl rfl) q43
                                                               have q49 := fun (q24 : ¬Tropic.Promo q9 true q10 q5) => have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q15 6 q5 1207 rfl rfl) q24 :);
                                                                 have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1207 7)) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 6))) q45 :);
                                                                 have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q27 _ q29) _ q46 :);
                                                                 (Tropic.Lin.finish q9 q15 true q10 true (Tropic.Pack.spot (Nat.pow 1207 0)) (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 3)) (Tropic.Pack.spot (Nat.pow 1207 0))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 1207 4))))) 100) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 5)) 1) (Tropic.Pack.swap
                                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 4)) 100))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 7)) (Tropic.Pack.spot
                                                                    (Nat.pow 1207 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 6))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 3)) 100)) (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 1207 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 6))))) q47 99 (@Tropic.checked q9 q15 _ 1207 rfl rfl) (Tropic.Step.pos_one q9) :)
                                                               have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49)
                                                               have q64 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q49)
                                                               have q76 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q9 q15 q3 _ (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 5 _ 1207 rfl rfl) 1 2
                                                                 (@Tropic.Op.scaleMul q9 _ _ q3 1 2 (@Tropic.Op.flipMul q9 _ _ q3 rfl) (@Tropic.Op.castRow q9 2)))
                                                               have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q15 _ q20 2) _ q76
                                                               have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q15 _ (@Tropic.Lin.radd q9 q15 q2 _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) q10 _
                                                                 (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 4 _ 1207 rfl rfl) rfl) 200) _ q77
                                                               have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
                                                               have q91 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q40)
                                                               have q98 := fun (q11 : ¬Tropic.Cmp q9 (Scale.v g) q5 q10) => have q53 := (fun (q23 : Tropic.Cmp q9 q19 q5 q10) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                 (Tropic.spot_intro q9 q15 6 q5 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) q23 (Tropic.Step.cmp_link _ q19 _ _ q50 q14) (Tropic.Mag.twoMark q9
                                                                 (Scale.v g)) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 6 q5 1207 rfl rfl) q11 q14 _ q51
                                                                 (@Tropic.checked q9 q15 _ 1207 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                 (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) q53 :); have q55 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) q54 100 :);
                                                                 have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q22) _ q55 :); have q59 := (fun (q57 : Tropic.Cmp q9 q19 q5 q2) =>
                                                                 have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 6 q5 1207 rfl rfl) q11 q14 _
                                                                 (@Tropic.Mag.plus q9 q15 _ _ (@Tropic.Mag.weak q9 q15 _ _ q2 _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) q10 _ (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) m
                                                                 (@Tropic.Step.cmp_link q9 q19 q5 q2 q57 (Tropic.Step.cmp_link _ q19 _ _ q50 q14)) (@Tropic.Mag.rootMark q9 _)) _ (@Tropic.Mag.weak q9 q15 _ q19 q5 _
                                                                 (Tropic.spot_intro q9 q15 6 q5 1207 rfl rfl) q2 _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) q57 (Tropic.Step.cmp_link _ q19 _ _ q50 q14) (Tropic.Mag.twoMark q9
                                                                 (Scale.v g)))) (@Tropic.checked q9 q15 _ 1207 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                 (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) q59 :); have q61 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 3))) q60 100 :); have q66 := (fun
                                                                 (q18 : ¬Tropic.Cmp q9 q19 q5 q4) => have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q15 7 q4 1207 rfl rfl) q18 :);
                                                                 have q63 := (Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 7))) q62 :); (Tropic.Lin.finish q9 q15 true q5 true (Tropic.Pack.spot
                                                                 (Nat.pow 1207 6)) (Tropic.spot_intro q9 q15 6 q5 1207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 1207 3)) (Tropic.Pack.spot (Nat.pow 1207 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 4)))) 100) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 4)) 100)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 7)) (Tropic.Pack.spot (Nat.pow 1207 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 6)))))) (Tropic.Pack.times
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) 100)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 3))) 100) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 1207 7))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q63) 0 (@Tropic.checked q9 q15 _ 1207 rfl rfl) q64 :) :); have q67 := (Tropic.Step.cmp_link _ _ _ _
                                                                 (Classical.byContradiction q66) (Tropic.Step.cmp_link _ q19 _ _ q50 q14) :); have q68 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) _ _
                                                                 (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 7 q4 1207 rfl rfl) rfl q67 :); have q69 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q68 :);
                                                                 have q72 := (fun (q70 : Tropic.Good q9 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) (Tropic.Step.cmp_link _ q19 _ _ q50 q14)
                                                                 (Tropic.Step.prod_left q9 q2 q3 q4 rfl q70) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) _ _
                                                                 (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) m q72 (Tropic.Mag.rootMark q9 (Scale.v g)) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                 (Tropic.spot_intro q9 q15 6 q5 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 7 q4 1207 rfl rfl) (Classical.byContradiction q66) (Tropic.Step.cmp_link _ q19 _ _ q50 q14)
                                                                 (Tropic.Mag.twoMark q9 (Scale.v g)) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 6 q5 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 7 q4 1207 rfl rfl)
                                                                 (Classical.byContradiction q66) (Tropic.Step.cmp_link _ q19 _ _ q50 q14) (Tropic.Mag.rootMark q9 q19) :); have q85 := (fun (q79 : Tropic.Cmp q9 q19 q3 q10) =>
                                                                 have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) q79
                                                                 (Tropic.Step.cmp_link _ q19 _ _ q81 q14) (Tropic.Mag.rootMark q9 q19) :); have q83 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q15 q19 _ (@Tropic.Mag.ofUnit q9 q15 q19 _
                                                                 (Tropic.Mag.negUnit _ _ _ q16)) _ (@Tropic.Mag.ofUnit q9 q15 q19 _ q68)) _ (Tropic.Mag.plus _ _ _ _ q80 _ q82) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                 (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 6 q5 1207 rfl rfl) q59 q72 _ q83 (@Tropic.checked q9 q15 _ 1207 rfl rfl) :);
                                                                 (Tropic.Mag.finish _ _ q84 :) :); have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) q85 :);
                                                                 have q87 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) q86 200 :); have q93 := (fun (q75 : ¬Tropic.Cmp q9 q19 q3 q2) =>
                                                                 have q88 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) q75 :); have q89 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 1207 3))) q88 200 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q78) _ (Tropic.Lin.plus _ _ _ _ _ q87 _ q89) :);
                                                                 (Tropic.Lin.finish q9 q15 true q3 true (Tropic.Pack.spot (Nat.pow 1207 2)) (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 3)) (Tropic.Pack.spot (Nat.pow 1207 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 4)))) 200)
                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                 (Tropic.Pack.spot (Nat.pow 1207 4)) 100)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 2)) 1) (Tropic.Pack.swap
                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 5)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) 200)
                                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 3))) 200))) q90 0 (@Tropic.checked q9 q15 _ 1207 rfl rfl) q91 :) :);
                                                                 have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) (Classical.byContradiction q93)
                                                                 (Tropic.Step.cmp_link _ q19 _ _ q81 q14) (Tropic.Mag.twoMark q9 (Scale.v g)) :); have q95 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q73 2) _
                                                                 (Tropic.Mag.plus _ _ _ _ q74 _ q94) :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q69) _ q95 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                 (@Tropic.spot_intro q9 _ 0 q10 1207 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 6 q5 1207 rfl rfl) q11 q14 _ q96 (@Tropic.checked q9 q15 _ 1207 rfl rfl) :);
                                                                 (Tropic.Mag.finish _ _ q97 :)
                                                               have q115 := fun (q99 : ¬Tropic.Cmp q9 (Scale.v g) q3 q10) => have q103 := (fun (q101 : Tropic.Cmp q9 q19 q3 q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q15 _ _ q10 _
                                                                 (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) q3 _ (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) q99 q14 _ (@Tropic.Mag.weak q9 q15 _ q19 q3 _
                                                                 (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) q10 _ (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) q101 (Tropic.Step.cmp_link _ q19 _ _ q81 q14) (Tropic.Mag.twoMark q9
                                                                 (Scale.v g))) (@Tropic.checked q9 q15 _ 1207 rfl rfl)) :); have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) q103 :);
                                                                 have q105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) q104 200 :); have q110 := (fun (q100 : ¬Tropic.Cmp q9 q19 q3 q2) =>
                                                                 have q106 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) q100 :); have q107 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 1207 3))) q106 200 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q78) _ (Tropic.Lin.plus _ _ _ _ _ q105 _ q107) :);
                                                                 (Tropic.Lin.finish q9 q15 true q3 true (Tropic.Pack.spot (Nat.pow 1207 2)) (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 3)) (Tropic.Pack.spot (Nat.pow 1207 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 4)))) 200)
                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                 (Tropic.Pack.spot (Nat.pow 1207 4)) 100)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 2)) 1) (Tropic.Pack.swap
                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 5)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) 200)
                                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 3))) 200))) q108 0 (@Tropic.checked q9 q15 _ 1207 rfl rfl) q91 :) :);
                                                                 have q111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) (Tropic.Step.cmp_link _ q19 _ _ q81 q14) :); have q112 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                 (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) m q111 (Tropic.Mag.rootMark q9 (Scale.v g)) :);
                                                                 have q113 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 3 q2 1207 rfl rfl) (Classical.byContradiction q110)
                                                                 (Tropic.Step.cmp_link _ q19 _ _ q81 q14) (Tropic.Mag.twoMark q9 (Scale.v g)) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                 (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) q99 q14 _ (Tropic.Mag.plus _ _ _ _ q112 _ q113)
                                                                 (@Tropic.checked q9 q15 _ 1207 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :)
                                                               have q119 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q15 _ _ (@Tropic.Mag.weak q9 q15 _ _ q3 _ (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) q10 _
                                                                 (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) (Classical.byContradiction q115) (Tropic.Step.cmp_link _ q19 _ _ q81 q14) (Tropic.Mag.rootMark q9 (Scale.v g))) 2) _
                                                                 (@Tropic.Mag.ofUnit q9 q15 _ _ (@Tropic.Mag.ofMul q9 q15 q3 _ (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) q3 _ (Tropic.spot_intro q9 q15 2 q3 1207 rfl rfl) q6 _
                                                                 (@Tropic.spot_intro q9 q15 1 q6 1207 rfl rfl) rfl (@Tropic.Step.prod_nz q9 q3 q3 q6 rfl (Tropic.Step.cmp_link _ q19 _ _ q81 q14) (Tropic.Step.cmp_link _ q19 _ _ q81 q14))))
                                                               have q120 := Tropic.checked q9 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 0))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 2)) (Tropic.Pack.spot (Nat.pow 1207 2)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 1))))))) 1207 rfl rfl
                                                               have q122 := fun (q1 : ¬(Scale.Mod g q5 ∧ Scale.Mod g q3 ∧ Scale.Mod g q6)) => have q118 := (fun (q7 : Tropic.Cmp q9 (Scale.v g) q6 q10) => have q116 := (@And.intro
                                                                 (Scale.Mod g q3) (Scale.Mod g q6) (Classical.byContradiction q115) q7 :); have q117 := (@And.intro (Scale.Mod g q5) _ (Classical.byContradiction q98) q116 :); (q1 q117 :) :);
                                                                 have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q15 0 q10 1207 rfl rfl) _ _ (Tropic.spot_intro q9 q15 1 q6 1207 rfl rfl) q118 q14 _
                                                                 (Tropic.Mag.plus _ _ _ _ q17 _ q119) q120 :); (Tropic.Mag.finish _ _ q121 :)
                                                               exact Classical.byContradiction q122)
    have := Scale.small_hFin m0.1
    apply g.pocket_fun
    rw [log_card_fun,hcard_hFin]
    have := Scale.small_hFin m0.2.1
    have := Scale.small_hFin m0.2.2
    have q : g.Mod (hlog (hcard (HFin (shots k) ×ᵢ HFin (width k)))) :=
      log_nmod Scale.Small.mod
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := hlog (hnatCast (hcard (ProdObj (HFin (shots k)) (HFin (width k)))))
     let qq3 := hnatCast (width k) * qq2
     have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
     let qq8 := Tropic.Step.one qq6
     have qq12 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq3) (Tropic.fork qq6 2 (fun h => hnatCast (width k)) fun h => qq2) }) 0 qq8 11 rfl rfl
     have qq13 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq12)
     have qq21 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq3) (Tropic.fork qq6 2 (fun h => hnatCast (width k)) fun h => qq2) }) 1 qq3 11 rfl rfl
     have qq22 := Tropic.checked qq6 ({ base := 11, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq3) (Tropic.fork qq6 2 (fun h => hnatCast (width k)) fun h => qq2) }) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
     have qq24 := fun (qq1 : ¬Scale.Mod g qq3) => have qq10 := (fun (qq4 : Tropic.Good qq6 false false (hnatCast (width k))) => have qq7 := (Tropic.Step.prod_left qq6 (hnatCast (width k)) qq2 qq3 rfl qq4 :); (Tropic.Step.cmp_z qq6
       (Scale.v g) qq3 qq8 qq1 qq7 :) :); have qq11 := (Tropic.Step.cmp_link qq6 (Scale.v g) (hnatCast (width k)) qq8 (And.left (@And.right _ _ m0)) qq10 :); have qq14 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v g) _ qq13) _
       (@Tropic.Mag.ofUnit qq6 _ _ _ (@Tropic.Mag.ofMul qq6 _ _ _ (@Tropic.spot_intro qq6 _ 2 _ 11 rfl rfl) qq2 _ (@Tropic.spot_intro qq6 _ 3 qq2 11 rfl rfl) qq3 _ (@Tropic.spot_intro qq6 _ 1 qq3 11 rfl rfl) rfl
       (@Tropic.Step.cmp_z qq6 _ qq3 qq8 qq1))) :); have qq18 := (fun (qq15 : Tropic.Good qq6 false false qq2) => have qq16 := (Tropic.Step.prod_right qq6 (hnatCast (width k)) qq2 qq3 rfl qq15 :); (Tropic.Step.cmp_z qq6
       (Scale.v g) qq3 qq8 qq1 qq16 :) :); have qq19 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq6 _ 3 qq2 11 rfl rfl) _ _ qq12 q qq18 (Tropic.Mag.rootMark qq6 (Scale.v g)) :); have qq20 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak qq6 _ _ _ _ _ (@Tropic.spot_intro qq6 _ 2 _ 11 rfl rfl) qq8 _ qq12 (And.left (@And.right _ _ m0)) qq10 (@Tropic.Mag.rootMark qq6 _)) _ qq19 :); have qq23 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq12 _ _ qq21 qq1 qq11 _
       (Tropic.Mag.plus _ _ _ _ qq14 _ qq20) qq22 :); (Tropic.Mag.finish _ _ qq23 :)
     exact Classical.byContradiction qq24)
end Rigging

namespace Params

variable (z : Params)

set_option maxHeartbeats 4000000 in
lemma depth_bound :
    (z.depth:ℝˢ) * hlog 2 ≤ hlog (hcard z.L) + hlog z.k.dg := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ℕ → ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ
     (nat_lit 0) Zero.toOfNat0) n) → ∀ (K0 : ℝ), (1 ≤ K0) → ∀ (x10 : NumberField.IsTotallyComplex fld.K), ∀ (x11 : Finite L), ∀ (x12 : Nonempty L), let this : @NumberField.IsTotallyComplex fld.K fld.field := x10; let this : Finite L := x11;
     let this : Fintype L := @Fintype.ofFinite L this; let this : Nonempty L := x12; @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (Nat.log (@OfNat.ofNat Nat (nat_lit 2)
     (instOfNatNat (nat_lit 2))) (Nat.card (Prod L (@Arch fld.K fld.field))))) (Real.log (@Nat.cast Real Real.instNatCast (nat_lit 2)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@Nat.cast Real Real.instNatCast
     (Nat.card L))) (Real.log (@Nat.cast Real Real.instNatCast (@Module.finrank Rat fld.K Rat.semiring (@Semiring.toAddCommMonoid fld.K (@DivisionSemiring.toSemiring fld.K (@Semifield.toDivisionSemiring fld.K
     (@Field.toSemifield fld.K fld.field)))) (@Algebra.toModule Rat fld.K Rat.commSemiring (@DivisionSemiring.toSemiring fld.K (@Semifield.toDivisionSemiring fld.K (@Field.toSemifield fld.K fld.field))) (@DivisionRing.toRatAlgebra fld.K
     (@Field.toDivisionRing fld.K fld.field) (NF.dg._proof_2 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit fld)))))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.k
      let q14 := z.L
      let q32 := fixed ℝ
      have q54 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q55 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (depth z)) (hlog 2)
      let q67 := hcard q14
      let q68 : (Hy ℝ) := hnatCast q67
      let q69 := hlog q68
      let q70 := hlog (NF.dg q4)
      have q124 := fun (q1 : ShelfModel.Stage) => have q122 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q120 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q118 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q116 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
        (q10.run i)) => have q114 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage q14 q12) => have q112 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) =>
        have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q15 :); have q110 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage z.T q17) => have q108 := (fun (q19 : Reidx q15.stage)
        (q20 : ∀ (i : ShelfModel.Sample), q17 (q19.run i) = q17 (q19.run i)) => have q106 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q19.stage z.n q21) => have q104 := (fun (q23 : Reidx q19.stage) (q24 : ∀ (i : ShelfModel.Sample), q21
        (q23.run i) = q21 (q23.run i)) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage ℕ 0) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q21 (q23.run i)) q25 (Rep.reidx q22 q23) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :); have q46 := (Rep.reidx
        (Rep.reidx (Rep.reidx q13 q15) q19) q23 :); have q102 := (fun (q28 : Reidx q23.stage) (q29 : ∀ (i : ShelfModel.Sample), 0 < q21 (q23.run (q28.run i))) => have q41 := (Rep.reidx (Rep.reidx (Rep.reidx q40 q19) q23) q28 :);
        have q100 := (fun (q30 : ShelfModel.Sample → ℝ) (q31 : Rep q28.stage z.K0 q30) => have q98 := (fun (q33 : Reidx q28.stage) (q34 : ∀ (i : ShelfModel.Sample), q30 (q33.run i) = q30 (q33.run i)) =>
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std q33.stage ℝ 1) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ z.K0 _ (fun i =>
        q30 (q33.run i)) q35 (Rep.reidx q31 q33) :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q96 := (fun (q38 : Reidx q33.stage) (q39 : ∀ (i : ShelfModel.Sample), 1 ≤ q30 (q33.run (q38.run i))) =>
        have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run i))))))))))
        (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q41 q33) q38) :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => NumberField.IsTotallyComplex ρ.2.K) _ _ q42 :); have q47 := (Rep.reidx (Rep.reidx
        (Rep.reidx q46 q28) q33) q38 :); have q94 := (fun (q44 : Reidx q38.stage) (q45 : ∀ (i : ShelfModel.Sample), NumberField.IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run
        (q44.run i))))))))))).K) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => q12 (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run i))))))))
        (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q47 q44) :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q48 :); have q92 := (fun (q50 : Reidx q44.stage) (q51 : ∀ (i : ShelfModel.Sample), Finite (q12
        (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run i)))))))))) => have q90 := (fun (q52 : Reidx q50.stage) (q53 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run
        (q44.run (q50.run (q52.run i))))))))))) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q12 (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run
        (q52.run i)))))))))) (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q47 q44) q50) q52) :); have q57 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q41 q33) q38) q44) q50) q52 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run
        (q44.run (q50.run (q52.run i))))))))))))) q56 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (depth._proof_1 z) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (depth z) _ (fun i => Nat.log 2
        (Nat.card (q12 (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run i))))))))) × Arch (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run
        (q52.run i))))))))))))).K))) (@Transfer.Prog.models_empty q52.stage) q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (depth z)) _ q60 :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q32 _ (hnatCast (depth z)) _ (fun i => Nat.cast (Nat.log 2 (Nat.card (q12 (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run i))))))))) × Arch (q2 (q5.run (q7.run (q10.run (q15.run (q19.run
        (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run i))))))))))))).K)))) (@Transfer.Prog.models_empty q52.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q52.stage) (@Transfer.tr_std q52.stage ℝ (Nat.cast 2)) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (hlog 2) _
        (fun i => Real.log (Nat.cast 2)) q62 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (hnatCast (depth z) * hlog 2) _ (fun i => Nat.cast (Nat.log 2 (Nat.card (q12 (q15.run (q19.run (q23.run (q28.run (q33.run
        (q38.run (q44.run (q50.run (q52.run i))))))))) × Arch (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run i))))))))))))).K))) * Real.log (Nat.cast 2))
        (@Transfer.Prog.models_empty q52.stage) (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q65) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q14) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q14 _ _
        (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q47 q44) q50) q52)) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q67 _ (fun i => Nat.card (q12 (q15.run (q19.run
        (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run i))))))))))) (@Transfer.Prog.models_empty q52.stage) q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q67) _ q72 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q68 _ (fun i => Nat.cast (Nat.card (q12 (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run i))))))))))))
        (@Transfer.Prog.models_empty q52.stage) q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q68) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q69 _ (fun i => Real.log (Nat.cast (Nat.card
        (q12 (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run i))))))))))))) (@Transfer.Prog.models_empty q52.stage) q75 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q4) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q52.stage) q57) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (NF.dg q4) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q5.run
        (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run i))))))))))))).K)) (@Transfer.Prog.models_empty q52.stage) q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
        (NF.dg q4)) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q70 _ (fun i => Real.log (Nat.cast (Module.finrank ℚ (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run
        (q50.run (q52.run i))))))))))))).K))) q76 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q69 q70) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (q69 + q70) _
        (fun i => Real.log (Nat.cast (Nat.card (q12 (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run i)))))))))))) + Real.log (Nat.cast (Module.finrank ℚ (q2 (q5.run (q7.run (q10.run (q15.run (q19.run
        (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run i))))))))))))).K))) q66 q81 :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q82 :);
        have q88 : (∀ (q84 : ShelfModel.Sample), let this := q45 (q50.run (q52.run q84)); let this := q51 (q52.run q84); let this := Fintype.ofFinite (q12 (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run
          (q52.run q84)))))))))); let this := q53 q84; Nat.cast (Nat.log 2 (Nat.card (q12 (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run q84))))))))) × Arch (q2 (q5.run (q7.run (q10.run (q15.run (q19.run
          (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run q84))))))))))))).K))) * Real.log (Nat.cast 2) ≤ Real.log (Nat.cast (Nat.card (q12 (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run
          (q52.run q84)))))))))))) + Real.log (Nat.cast (Module.finrank ℚ (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q33.run (q38.run (q44.run (q50.run (q52.run q84))))))))))))).K))) := (fun
        (q84 : ShelfModel.Sample) => let q85 := (q33.run (q38.run (q44.run (q50.run (q52.run q84)))) :); let q86 := (q19.run (q23.run (q28.run q85)) :); (q0 _ (q8 (q10.run (q15.run q86))) _ (q17 q86) _ (q29 q85) _ (q39 (q44.run (q50.run
        (q52.run q84)))) (q45 (q50.run (q52.run q84))) (q51 (q52.run q84)) (q53 q84) :) :); (Transfer.doneBase q52.stage _ (Transfer.finish _ _ q83 q88) :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _
        (@Transfer.tr_nonempty _ q14 _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q47 q44) q50)) q90 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite q14) _ q49) q92 :) :);
        (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q43 q94 :) :); (Transfer.dischargeProof _ _ _ (@And.left _ _ (@Ambient.bound_K0 _)) _ q37 q96 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q31 q31) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℝ) q100 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q27 q102 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q22 q22) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage Type ℕ) q106 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q18 q18) q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q110 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q112 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q114 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q116 :) :); (Transfer.discharge _ _ (NF.kits q4) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q5))) q118 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q122 :)
      exact Transfer.doneClose _ _ q124); intro fld kit L T n hn K0 hK _ _ _ _ _ _ _)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Arch _),
    show Fintype.card (Arch _) = _ from NumberField.Embeddings.card _ _]
  have cp : 0 < Nat.card L := Nat.card_pos
  have fp : 0 < Module.finrank ℚ fld.K := Module.finrank_pos
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.pow_log_le_self 2 (by positivity)

set_option maxHeartbeats 4000000 in
lemma windup (l : hlog z.k.dg ≤ (k:ℝˢ) * hlog 2) :
    ∃ f : z.Ribbon, f.Fit k := by
  change ∃ f : z.Ribbon, (∀ ⦃i j⦄, f i = f j → i = j) ∧ ∀ σ, f σ < _
  (suffices q0 : ∀ (fld : StationField) (kit : Kit fld.K) (L : Type) (T n : ℕ), OfNat.ofNat (nat_lit 0) < n → ∀ (K0 : ℝ), OfNat.ofNat (nat_lit 1) ≤ K0 → ∀ (hx : NumberField.IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) {k : ℕ}, Real.log (Nat.cast (Module.finrank ℚ fld.K)) ≤ Nat.cast k * Real.log (Nat.cast (nat_lit 2)) → let this : NumberField.IsTotallyComplex fld.K := hx; let this : Finite L := hf;
     let this : Fintype L := Fintype.ofFinite L; let this : Nonempty L := he; ∃ (f : Gal(fld.K/ℚ) → ℕ), (∀ ⦃i j : Gal(fld.K/ℚ)⦄, f i = f j → i = j) ∧ ∀ (σ : Gal(fld.K/ℚ)), f σ < Nat.cast (nat_lit 2) ^ k from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      have q60 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q61 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast k) (hlog 2)
      let q75 := NF.Gal q5
      let q83 := Arr q75 (fixed ℕ)
      have q174 := fun (q1 : ShelfModel.Stage) => have q172 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q170 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q168 := (fun (q8 : Reidx q6.stage) (q9 : (i : ShelfModel.Sample) → Kit (q2 (q6.run (q8.run i))).K) (q10 : Rep q8.stage z.kit q9) => have q166 := (fun (q11 : Reidx q8.stage) (q12 : ∀ (i : ShelfModel.Sample), q9 (q11.run i) = q9
        (q11.run i)) => have q164 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q11.stage z.L q13) => have q162 := (fun (q15 : Reidx q11.stage) (q16 : ∀ (i : ShelfModel.Sample), q13 (q15.run i) = q13 (q15.run i)) =>
        have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q11) q15 :); have q160 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage z.T q17) => have q158 := (fun (q19 : Reidx q15.stage)
        (q20 : ∀ (i : ShelfModel.Sample), q17 (q19.run i) = q17 (q19.run i)) => have q156 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q19.stage z.n q21) => have q154 := (fun (q23 : Reidx q19.stage) (q24 : ∀ (i : ShelfModel.Sample), q21
        (q23.run i) = q21 (q23.run i)) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage ℕ 0) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q21 (q23.run i)) q25 (Rep.reidx q22 q23) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :); have q45 := (Rep.reidx
        (Rep.reidx (Rep.reidx q14 q15) q19) q23 :); have q152 := (fun (q28 : Reidx q23.stage) (q29 : ∀ (i : ShelfModel.Sample), 0 < q21 (q23.run (q28.run i))) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q19) q23) q28 :);
        have q150 := (fun (q30 : ShelfModel.Sample → ℝ) (q31 : Rep q28.stage z.K0 q30) => have q148 := (fun (q32 : Reidx q28.stage) (q33 : ∀ (i : ShelfModel.Sample), q30 (q32.run i) = q30 (q32.run i)) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std q32.stage ℝ 1) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.K0 _
        (fun i => q30 (q32.run i)) q34 (Rep.reidx q31 q32) :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q35 :); have q146 := (fun (q37 : Reidx q32.stage) (q38 : ∀ (i : ShelfModel.Sample), 1 ≤ q30 (q32.run
        (q37.run i))) => have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run i))))))))))
        (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q40 q32) q37) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => NumberField.IsTotallyComplex ρ.2.K) _ _ q41 :); have q46 := (Rep.reidx (Rep.reidx
        (Rep.reidx q45 q28) q32) q37 :); have q144 := (fun (q43 : Reidx q37.stage) (q44 : ∀ (i : ShelfModel.Sample), NumberField.IsTotallyComplex (q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run
        (q43.run i))))))))))).K) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q13 (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run i))))))))
        (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q46 q43) :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q47 :); have q142 := (fun (q49 : Reidx q43.stage) (q50 : ∀ (i : ShelfModel.Sample), Finite (q13
        (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run i)))))))))) => have q140 := (fun (q51 : Reidx q49.stage) (q52 : ∀ (i : ShelfModel.Sample), Nonempty (q13 (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run
        (q43.run (q49.run (q51.run i))))))))))) => have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run
        (q51.run i))))))))))))) (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q40 q32) q37) q43) q49) q51) :);
        have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q15.run
        (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run i))))))))))))).K)) (@Transfer.Prog.models_empty q51.stage) q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (NF.dg q5)) _ q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (NF.dg q5)) _ (fun i => Real.log (Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run
        (q49.run (q51.run i))))))))))))).K))) (@Transfer.Prog.models_empty q51.stage) q58 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q51.stage)
        (@Transfer.tr_std q51.stage ℝ (Nat.cast 2)) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q65 :); have q138 := (fun (q53 : ShelfModel.Sample → ℕ) (q54 : Rep q51.stage k q53) =>
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q53 (@Transfer.Prog.models_empty q51.stage) q54 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q62 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast k) _ (fun i => Nat.cast (q53 i)) (@Transfer.Prog.models_empty q51.stage) q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q64 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast k * hlog 2) _ (fun i => Nat.cast (q53 i) * Real.log (Nat.cast 2)) q59
        (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q67) :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q68 :); have q137 := (fun (q70 : Reidx q51.stage) (q71 : ∀ (i : ShelfModel.Sample), Real.log (Nat.cast
        (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run i)))))))))))))).K)) ≤ Nat.cast (q53 (q70.run i)) * Real.log (Nat.cast 2)) =>
        have q72 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q40 q32) q37) q43) q49) q51) q70 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _
        (fun i => q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run i)))))))))))))) (@Transfer.Prog.models_empty q70.stage) q72 :);
        have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q73 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q75 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q15.run (q19.run
        (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run i)))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q70.stage) q74 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (fixed ℕ) _ (fun i => ℕ) q76 (@Transfer.tr_std q70.stage Type ℕ) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q128 := (fun (q79 : Ribbon z) (q80 : Reidx q70.stage)
        (q81 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run (q80.run i))))))))))))))).K/ℚ) → ℕ) (q82 : Rep q80.stage q79 q81) =>
        have q106 := (fun (q84 : NSA.Obj.El q75) (q85 : Reidx q80.stage) (q86 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run (q80.run
        (q85.run i)))))))))))))))).K/ℚ)) (q87 : Rep q85.stage q84 q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run
        (q43.run (q49.run (q51.run (q70.run (q80.run (q85.run i)))))))))))))))) (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q72 q80) q85) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Gal(ρ.2.K/ℚ)) _ _ q88 :); have q104 := (fun (q90 : NSA.Obj.El q75) (q91 : Reidx q85.stage) (q92 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run
        (q51.run (q70.run (q80.run (q85.run (q91.run i))))))))))))))))).K/ℚ)) (q93 : Rep q91.stage q90 q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q15.run
        (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run (q80.run (q85.run (q91.run i))))))))))))))))) (@Transfer.Prog.models_empty q91.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q72 q80) q85) q91) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q75 _ (fun i => Gal((q2
        (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run (q80.run (q85.run (q91.run i))))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q91.stage) q95 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q96 (@Transfer.tr_std q91.stage Type ℕ) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q83 _ q79 _
        (fun i => q81 (q85.run (q91.run i))) q97 (@Rep.reidx _ q83 _ q79 _ (@Rep.reidx _ q83 _ q79 q81 q82 q85) q91) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q75 _ q84 _ (fun i => q86 (q91.run i)) q98
        (@Rep.reidx _ q75 _ q84 q86 q87 q91) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q75 (fixed ℕ) q79 q84) _ q99 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q75 (fixed ℕ) q79 q90) _
        (@Transfer.Prog.models_push _ _ _ q75 _ q90 _ q92 q98 q93) :); have q102 := (Transfer.tr_eq _ _ (ieval q79 q84) (ieval q79 q90) _ _ q100 q101 :); (Transfer.tr_arrow _ _ _ _ q102 (@Transfer.tr_eq _ q75 _ q84 q90 _ q92
        (@Rep.reidx _ q75 _ q84 q86 q87 q91) q93) :) :); (Transfer.tr_all q75 _ (fun ⦃j⦄ => ieval q79 q84 = ieval q79 j → q84 = j) (fun i ⦃j⦄ => q81 (q85.run i) (q86 i) = q81 (q85.run i) j → q86 i = j) q89 q104 :) :);
        have q107 := (Transfer.tr_all q75 _ (fun ⦃i⦄ => ∀ ⦃j : NSA.Obj.El q75⦄, ieval q79 i = ieval q79 j → i = j) (fun i ⦃i_1⦄ => ∀ ⦃j : Gal((q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run
        (q49.run (q51.run (q70.run (q80.run i))))))))))))))).K/ℚ)⦄, q81 i i_1 = q81 i j → i_1 = j) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ _ _ q72 q80))) q106 :); have q126 := (fun (q108 : NSA.Obj.El q75) (q109 : Reidx q80.stage) (q110 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run
        (q43.run (q49.run (q51.run (q70.run (q80.run (q109.run i)))))))))))))))).K/ℚ)) (q111 : Rep q109.stage q108 q110) => have q112 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run
        (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run (q80.run (q109.run i)))))))))))))))) (@Transfer.Prog.models_empty q109.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q72 q80) q109) :);
        have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q75 _ (fun i => Gal((q2 (q6.run (q8.run (q11.run (q15.run (q19.run
        (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run (q80.run (q109.run i)))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q109.stage) q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q114 (@Transfer.tr_std q109.stage Type ℕ) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q83 _ q79 _ (fun i => q81 (q109.run i)) q115
        (@Rep.reidx _ q83 _ q79 q81 q82 q109) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q75 _ q108 _ q110 q116 q111 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q75
        (fixed ℕ) q79 q108) _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q79 q108) _ (fun i => q81 (q109.run i) (q110 i)) (@Transfer.Prog.models_empty q109.stage) q118 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q109.stage) (@Transfer.tr_std q109.stage ℕ (Nat.cast 2)) :); have q121 := (Rep.reidx (Rep.reidx
        (Rep.reidx q54 q70) q80) q109 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q53 (q70.run (q80.run (q109.run i)))) q120 q121 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 k) _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ k : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q53 (q70.run (q80.run
        (q109.run i))) : (ShelfModel.Sample → ℕ)) :) q119 q123 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q124 :) :); have q127 := (@Transfer.tr_all q80.stage q75 (fun i => Gal((q2 (q6.run (q8.run (q11.run (q15.run (q19.run
        (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run (q80.run i))))))))))))))).K/ℚ)) (fun σ => ieval q79 σ < 2 ^ k :) (fun i σ => q81 i σ < Nat.cast 2 ^ q53 (q70.run (q80.run i)) :)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ q72 q80))) q126 :); (Transfer.tr_and _ _ _ _ q107 q127 :) :);
        have q129 := (Transfer.tr_ex q83 _ ((fun f => (∀ ⦃i j : NSA.Obj.El q75⦄, ieval f i = ieval f j → i = j) ∧ ∀ (σ : NSA.Obj.El q75), ieval f σ < 2 ^ k : (Ribbon z → Prop)) :) ((fun i f => (∀ ⦃i_1 j : Gal((q2 (q6.run (q8.run (q11.run
        (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run i)))))))))))))).K/ℚ)⦄, f i_1 = f j → i_1 = j) ∧ ∀ (σ : Gal((q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run
        (q43.run (q49.run (q51.run (q70.run i)))))))))))))).K/ℚ)), f σ < Nat.cast 2 ^ q53 (q70.run i) : ((i : ShelfModel.Sample) → (Gal((q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run
        (q51.run (q70.run i)))))))))))))).K/ℚ) → ℕ) → Prop)) :) q78 q128 :);
        have q135 : (∀ (q130 : ShelfModel.Sample), let this : NumberField.IsTotallyComplex (q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run q130)))))))))))))).K := q44
                                                     (q49.run (q51.run (q70.run q130))); let this : Finite (q13 (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run q130))))))))))) := q50 (q51.run
          (q70.run q130)); let this : Fintype (q13 (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run q130))))))))))) := Fintype.ofFinite (q13 (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run
          (q43.run (q49.run (q51.run (q70.run q130))))))))))); let this : Nonempty (q13 (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run q130))))))))))) := q52 (q70.run q130); ∃ (f : Gal((q2 (q6.run
          (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q70.run q130)))))))))))))).K/ℚ) → ℕ), (∀ ⦃i j : Gal((q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run
          (q37.run (q43.run (q49.run (q51.run (q70.run q130)))))))))))))).K/ℚ)⦄, f i = f j → i = j) ∧ ∀ (σ : Gal((q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run
          (q70.run q130)))))))))))))).K/ℚ)), f σ < Nat.cast (nat_lit 2) ^ q53 (q70.run q130) :) := (fun (q130 : ShelfModel.Sample) => let q131 := (q49.run (q51.run (q70.run q130)) :); let q132 := (q32.run (q37.run (q43.run q131)) :);
        let q133 := (q19.run (q23.run (q28.run q132)) :); (q0 _ (q9 (q11.run (q15.run q133))) _ (q17 q133) _ (q29 q132) _ (q38 (q43.run q131)) (q44 q131) (q50 (q51.run (q70.run q130))) (q52 (q70.run q130)) (q71 q130) :) :);
        (Transfer.doneBase q70.stage _ (Transfer.finish _ _ q129 q135) :) :); (Transfer.dischargeProof _ _ _ l _ q69 q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51.stage Type ℕ) q138 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q43) q49)) q140 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _
        (Transfer.tr_fact (IsHFinite z.L) _ q48) q142 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q42 q144 :) :); (Transfer.dischargeProof _ _ _ (@And.left _ _ (@Ambient.bound_K0 _)) _ q36 q146 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q31 q31) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℝ) q150 :) :); (Transfer.dischargeProof _ _ _
        (Settings.n_pos z.toSettings) _ q27 q152 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q22 q22) q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage Type ℕ) q156 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q18 q18) q158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q160 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q14 q14) q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage (Type 1) Type) q164 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q9 q9 q10 q10) q166 :) :);
        (Transfer.discharge _ _ (NF.kits q5) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q6))) q168 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q170 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q172 :)
      exact Transfer.doneClose _ _ q174); clear k windup l; intro fld kit L T n hn K0 hK _ _ _ k l _ _ _ _); push_cast at *
  have fp : 0 < Module.finrank ℚ fld.K := Module.finrank_pos
  rw [← Real.log_pow] at l
  have g := (Real.log_le_log_iff (by positivity) (by positivity)).mp l
  let e := Fintype.equivFin (fld.K ≃ₐ[ℚ] fld.K)
  refine ⟨fun σ => (e σ).val, fun _ _ h => e.injective (Fin.ext h), fun σ =>
    (e σ).isLt.trans_le ?_⟩
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  exact_mod_cast g

lemma notch_span {W : ℕˢ} (p : 0 < (W:ℝˢ))
    (h : hlog z.n + hlog 2 + hlog W ≤ (k:ℝˢ)*hlog 2) :
    logUnit z.n * W ≤ 2 ^ k := by
  have np : (0:ℝˢ) < z.n := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (Hy ℝ) := hnatCast z.n
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _ (@Settings.on_n _)))
                                exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5))
  have l := ScaleSeq.hlog_two
  (suffices q0 : ∀ {x8 : ℕ}, (@LT.lt ℝ _ 0 (Nat.cast x8)) → ∀ (capture : ℕ), ∀ {x11 : ℕ}, (Real.log (Nat.cast capture) + Real.log (Nat.cast (nat_lit 2)) + Real.log (Nat.cast x8) ≤ Nat.cast x11 * Real.log (Nat.cast
     (nat_lit 2))) → (@LT.lt ℝ _ 0 (Nat.cast capture)) → (OfNat.ofNat (nat_lit 1) / Nat.cast (nat_lit 2) ≤ Real.log (Nat.cast (nat_lit 2)) ∧ Real.log (Nat.cast (nat_lit 2)) ≤ OfNat.ofNat (nat_lit 1)) → @LE.le ℕ _ (@HMul.hMul ℕ ℕ ℕ _
     (@Nat.floor ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (Nat.cast capture) (@Real.log (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ OAI.NumberTheory.RankCircuits.Square.base._proof_1))))) x8) (Nat.cast (nat_lit 2) ^ x11) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q14 := z.n
      let q17 : (Hy ℝ) := hnatCast q14
      let q18 := hlog q17
      have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q20 := hlog 2
      let q21 := q18 + q20
      have q22 := @instAddHy._proof_1 ℝ Real.instAdd q21 (hlog (hnatCast W))
      have q39 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast k) q20
      have q53 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 2
      let q63 := logUnit q14
      have q93 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q91 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 W q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ W _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast W) _ q6 :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast W) _ (fun i => Nat.cast (q2 i)) q5 q7 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q8 :); have q90 := (fun (q10 : Reidx q1)
        (q11 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q10.run i)))) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q10.stage)
        (@Transfer.tr_std q10.stage ℝ (Nat.cast 2)) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q28 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ W _ (fun i => q2 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast W) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
        (hnatCast W) _ (fun i => Nat.cast (q2 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast W)) _ q35 :); have q88 := (fun (q12 : ShelfModel.Sample → ℕ)
        (q13 : Rep q10.stage q14 q12) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ q12 (@Transfer.Prog.models_empty q10.stage) q13 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q14) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q17 _ (fun i => Nat.cast (q12 i)) (@Transfer.Prog.models_empty q10.stage) q24 :);
        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q17) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q18 _ (fun i => Real.log (Nat.cast (q12 i))) (@Transfer.Prog.models_empty q10.stage) q26 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ (fun i => Real.log (Nat.cast 2)) q27 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q18 q20) _ q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q21 _ (fun i => Real.log (Nat.cast (q12 i)) + Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q10.stage) q31 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ (hlog (hnatCast W)) _ (fun i => Real.log (Nat.cast (q2 (q10.run i)))) q32 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q21 + hlog (hnatCast W)) _ (fun i => Real.log (Nat.cast (q12 i)) + Real.log
        (Nat.cast 2) + Real.log (Nat.cast (q2 (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q37) :); have q86 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q10.stage k q15) =>
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q15 (@Transfer.Prog.models_empty q10.stage) q16 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q40 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast k) _ (fun i => Nat.cast (q15 i)) (@Transfer.Prog.models_empty q10.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ (fun i =>
        Real.log (Nat.cast 2)) q42 q29 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast k * q20) _ (fun i => Nat.cast (q15 i) * Real.log (Nat.cast 2)) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q43) :);
        have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q44 :); have q85 := (fun (q46 : Reidx q10.stage) (q47 : ∀ (i : ShelfModel.Sample), Real.log (Nat.cast (q12 (q46.run i))) + Real.log (Nat.cast 2) + Real.log
        (Nat.cast (q2 (q10.run (q46.run i)))) ≤ Nat.cast (q15 (q46.run i)) * Real.log (Nat.cast 2)) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q46.stage)
        (@Transfer.tr_std q46.stage ℝ 0) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q17 _ (fun i => Nat.cast (q12 (q46.run i))) q48 (@Transfer.Prog.rep_read _ _ _ _ _ q4 (@hnatCast._proof_1 ℝ Real.instNatCast q14) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q14 _ _ (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ _ _ _ q12 q13 q46))) :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q49 :); have q84 := (fun
        (q51 : Reidx q46.stage) (q52 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q12 (q46.run (q51.run i))))) => have q54 := (Transfer.Prog.rep_read _ _ _ _ _ q53 _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q51.stage) (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ _)) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (1 / 2) _ (fun i =>
        1 / Nat.cast 2) (@Transfer.Prog.models_empty q51.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ (fun i => Real.log (Nat.cast 2)) q55 (@Transfer.Prog.rep_read _ _ _ _ _ q4 (hlog._proof_1 2) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q51.stage) (@Transfer.tr_std _ ℝ _))) :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ (fun i => Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q51.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q4 (hlog._proof_1 2) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q51.stage) (@Transfer.tr_std _ ℝ _))) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q58 (@Transfer.tr_std q51.stage ℝ 1) :);
        have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q59 :); have q82 := (fun (q61 : Reidx q51.stage) (q62 : ∀ (i : ShelfModel.Sample), 1 / Nat.cast 2 ≤ Real.log (Nat.cast 2) ∧ Real.log (Nat.cast 2) ≤ 1) =>
        have q64 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q46) q51) q61 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q12 (q46.run (q51.run (q61.run i))))
        (@Transfer.Prog.models_empty q61.stage) q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q14) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q63 _ (fun i => ⌊Nat.cast (q12 (q46.run
        (q51.run (q61.run i)))) / Real.log 2⌋₊) (@Transfer.Prog.models_empty q61.stage) q66 :); have q68 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q46) q51) q61 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ W _ (fun i => q2 (q10.run (q46.run (q51.run (q61.run i))))) q67 q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q63 W) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ (q63 * W) _ (fun i => ⌊Nat.cast (q12 (q46.run (q51.run (q61.run i)))) / Real.log 2⌋₊ * q2 (q10.run (q46.run (q51.run (q61.run i))))) (@Transfer.Prog.models_empty q61.stage) q70 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q61.stage) (@Transfer.tr_std q61.stage ℕ (Nat.cast 2)) :); have q73 := (Rep.reidx (Rep.reidx
        (Rep.reidx q16 q46) q51) q61 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q15 (q46.run (q51.run (q61.run i)))) q72 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 k) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ k : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q15 (q46.run (q51.run
        (q61.run i))) : (ShelfModel.Sample → ℕ)) :) q71 q75 :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q76 :); have q80 := (fun (q78 : ShelfModel.Sample) => q0 (q11 (q46.run (q51.run (q61.run q78)))) _ (q47
        (q51.run (q61.run q78))) (q52 (q61.run q78)) (q62 q78) :); (Transfer.doneBase q61.stage _ (Transfer.finish _ _ q77 q80) :) :); (Transfer.dischargeProof _ _ _ l _ (Transfer.tr_and _ _ _ _ q57 q60) q82 :) :);
        (Transfer.dischargeProof _ _ _ np _ q50 q84 :) :); (Transfer.dischargeProof _ _ _ h _ q45 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q10.stage Type ℕ) q88 :) :); (Transfer.dischargeProof _ _ _ p _ q9 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q91 :)
      exact Transfer.doneClose _ _ q93); clear k notch_span W p h np l; intro W p capture k h np l); push_cast at *
  rw [← Real.log_pow,← Real.log_mul np.ne' (by norm_num),← Real.log_mul (by positivity) p.ne',
    Real.log_le_log_iff (by positivity) (by positivity)] at h
  have lp : 0 < Real.log 2 := by linarith [l.1]
  have f := Nat.floor_le (div_nonneg np.le lp.le)
  rw [← Nat.cast_le (α:=ℝ)]
  rw [Nat.cast_mul,Nat.cast_pow]
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right (f.trans ?_) p.le) h
  rw [div_le_iff₀ lp,mul_assoc]
  exact le_mul_of_one_le_right np.le (by linarith [l.1])

/-- Guard count bound. -/
lemma guardTrim {n : ℕˢ} (p : g.Mod k) (m : g.Mod n) (d : g.Mod z.depth) (w : g.Mod z.ports) :
    g.Small (z.Guards k n) := by
  have := Scale.small_hFin p
  have := Scale.small_hFin w
  have := Scale.small_hFin (show g.Mod (n^2+1:ℕˢ) by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 : (Hy ℝ) := hnatCast n ^ 2 + 1
                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                 let q6 := Tropic.Step.one q5
                                                                 have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                 have q9 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h =>
                                                                   hnatCast n ^ 2) } : (Tropic.Basis q5)) :) 0 q6 13 rfl rfl
                                                                 have q10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q9)
                                                                 let q13 := Tropic.Step.two q5
                                                                 have q14 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) q6 _ q9 q2 _
                                                                   (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) rfl))
                                                                 have q18 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h =>
                                                                   hnatCast n ^ 2) } : (Tropic.Basis q5)) :) 3 ((hnatCast n ^ 2 : (Hy ℝ)) :) 13 rfl rfl
                                                                 have q24 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h =>
                                                                   hnatCast n ^ 2) } : (Tropic.Basis q5)) :) 2 (hnatCast n) 13 rfl rfl
                                                                 have q25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) ((hnatCast n ^ 2 : (Hy ℝ)) :)
                                                                 have q27 := Tropic.Mag.ofUnit q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h =>
                                                                   hnatCast n ^ 2) } : (Tropic.Basis q5)) :) (Scale.v g) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q10
                                                                 have q30 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h =>
                                                                   hnatCast n ^ 2) } : (Tropic.Basis q5)) :) 1 q2 13 rfl rfl
                                                                 have q31 := Tropic.checked q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h =>
                                                                   hnatCast n ^ 2) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2)
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 13 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
                                                                 have q33 := fun (q1 : ¬Scale.Mod g q2) => have q17 := (fun (q15 : Tropic.Cmp q5 q13 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q9 q2 _
                                                                   (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 _ _ q13 q2 _ (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) q6 _ q9 q15 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)
                                                                   (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 13 rfl rfl)) :); have q21 := (fun (q12 : (¬Tropic.Cmp q5 q13 q2 (hnatCast n ^ 2) :)) =>
                                                                   have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q17) (Tropic.Pack.spot (Nat.pow 13 3))
                                                                   (Tropic.Lin.ofSmall _ _ false _ false _ _ q18 q12) :); (Tropic.Lin.finish q5
                                                                   (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h =>
                                                                   hnatCast n ^ 2) } : (Tropic.Basis q5)) :) false q2 false (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q5 _ _ 13 rfl rfl)
                                                                   (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) :) :); have q23 := (fun (q11 : Tropic.Good q5 false false (hnatCast n)) => Tropic.Step.cmp_link _ _ _ _
                                                                   (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 _ _ 1 rfl) q11) :);
                                                                   have q26 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.ofPow _ _ _ _ q24 _ _ q18 _ q25 q23) :); have q28 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ _ _
                                                                   (@Tropic.Mag.weak q5 _ _ _ _ _ q24 q6 _ q9 m q23 (@Tropic.Mag.rootMark q5 _)) 2) _ (@Tropic.Mag.weak q5 _ _ q13 q2 _ (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) _ _ q18
                                                                   (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q29 := (Tropic.Mag.plus _ _ _ _
                                                                   (Tropic.Mag.plus _ _ _ _ q27 _ q26) _ q28 :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q30 q1 q8 _ q29 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                                 exact Classical.byContradiction q33))
  have : g.Small z.paddles :=
    ⟨inferInstance,by rw [card_paddles]; push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                     let q3 : (Hy ℝ) := (hnatCast (depth z) + 1) * 8
                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                     let q7 := Tropic.Step.one q6
                                                     have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                     let q11 := Tropic.Step.two q6
                                                     have q12 := Tropic.Op.flipMul q6 (hnatCast (depth z) + 1) 8 q3 rfl
                                                     have q13 := Tropic.Op.scaleMul _ _ _ _ _ _ q12 (Tropic.Op.castRow q6 8)
                                                     have q14 := Tropic.spot_intro q6 ({ base := 51, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast (depth z)) fun h => hnatCast
                                                       (depth z) + 1) }) 1 q3 51 rfl rfl
                                                     have q15 := Tropic.spot_intro q6 ({ base := 51, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast (depth z)) fun h => hnatCast
                                                       (depth z) + 1) }) 3 (hnatCast (depth z) + 1) 51 rfl rfl
                                                     have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ q13)
                                                     have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 2 _ 51 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 0 q7 51 rfl rfl) _ _
                                                       (@Tropic.spot_intro q6 _ 3 _ 51 rfl rfl) rfl) 8) _ q16
                                                     have q21 := Tropic.spot_intro q6 ({ base := 51, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast (depth z)) fun h => hnatCast
                                                       (depth z) + 1) }) 0 q7 51 rfl rfl
                                                     have q23 := Tropic.spot_intro q6 ({ base := 51, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast (depth z)) fun h => hnatCast
                                                       (depth z) + 1) }) 2 (hnatCast (depth z)) 51 rfl rfl
                                                     have q31 := Tropic.checked q6 ({ base := 51, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast (depth z)) fun h => hnatCast
                                                       (depth z) + 1) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 51 1)))))) 51 rfl rfl
                                                     have q33 := fun (q1 : ¬Scale.Mod g q3) => have q20 := (fun (q18 : Tropic.Cmp q6 q11 q3 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 _ _ _ q7 _
                                                       (@Tropic.spot_intro q6 _ 0 q7 51 rfl rfl) q3 _ q14 q1 q9 _ (@Tropic.Mag.weak q6 _ _ q11 q3 _ q14 q7 _ (@Tropic.spot_intro q6 _ 0 q7 51 rfl rfl) q18 (@Tropic.Step.cmp_z q6 _ q3 q7 q1)
                                                       (@Tropic.Mag.twoMark q6 _)) (@Tropic.checked q6 _ _ 51 rfl rfl)) :); have q22 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))
                                                       (Tropic.Lin.ofSmall _ _ false _ true _ _ q21 q20) 8 :); have q27 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 (hnatCast (depth z))) => have q24 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 51 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q23 q10) 8 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q17) _
                                                       (Tropic.Lin.plus _ _ _ _ _ q22 _ q24) :); (Tropic.Lin.finish q6 ({ base := 51, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast
                                                       (depth z)) fun h => hnatCast (depth z) + 1) }) false q3 true (Tropic.Pack.spot (Nat.pow 51 1)) (@Tropic.spot_intro q6 _ 1 q3 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.spot (Nat.pow 51 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3)))) 8)
                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 8)))))
                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0))) 8) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))) 8))) q25 0
                                                       (@Tropic.checked q6 _ _ 51 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v g) q3 q7 q1) :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z q6
                                                       (Scale.v g) q3 q7 q1) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q21 d q28 (Tropic.Mag.rootMark q6 (Scale.v g)) :); have q30 := (Tropic.Mag.plus _ _ _ _ q29 _
                                                       (@Tropic.Mag.weak q6 _ _ q11 q3 _ q14 _ _ q23 (Classical.byContradiction q27) (Tropic.Step.cmp_z q6 (Scale.v g) q3 q7 q1) (@Tropic.Mag.twoMark q6 _)) :);
                                                       have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q14 q1 q9 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                     exact Classical.byContradiction q33)⟩
  infer_instance

end Params
end OAI.NumberTheory.RankCircuits.Square
