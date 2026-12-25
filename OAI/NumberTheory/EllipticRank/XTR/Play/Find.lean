-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Tap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain Tally

abbrev divisor := pool*dry

namespace Deck

/-- Reserve variance proxy, before scaling by divisor. -/
def raw (d : Deck E) (s : Bit := plus) := d.path spare spread s N

def probe (G : Scale) (t : ℝˢ) : Curve G where
  run x := if t ≤ x then 1 else 0
  mono := by intro x y h; dsimp; split_ifs <;> (first
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                   let q4 := Tropic.Step.one q3
                                                   let q5 := Tropic.Op.sub q3 q4 q4
                                                   have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q5) fun h => q4 }) 0 q5 5 rfl rfl
                                                   have q7 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q5) fun h => q4 }) 1 q4 5 rfl rfl
                                                   have q8 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q7 (Tropic.Op.subRow q3 q4 q4)
                                                   have q9 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                                   have q14 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 1)) => have q12 := (fun (q10 : Tropic.Good q3 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q4 q4) q10) :);
                                                     (Tropic.Lin.finish q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q5) fun h => q4 }) true q5 true (Tropic.Pack.spot (Nat.pow 5 0)) (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl)
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) q9 0
                                                        (@Tropic.checked q3 _ _ 5 rfl rfl) q12 :)
                                                   exact Classical.byContradiction q14)
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                   let q4 := Tropic.Op.sub q3 t y
                                                   have q5 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 x y) (Tropic.fork q3 1 (fun h => y) fun h => x)) (Tropic.fork q3 3
                                                     (fun h => Tropic.Op.sub q3 t x) (Tropic.fork q3 4 (fun h => t) fun h => q4)) }) 3 (Tropic.Op.sub q3 t x) 13 rfl rfl
                                                   have q6 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 x y) (Tropic.fork q3 1 (fun h => y) fun h => x)) (Tropic.fork q3 3
                                                     (fun h => Tropic.Op.sub q3 t x) (Tropic.fork q3 4 (fun h => t) fun h => q4)) }) 2 x 13 rfl rfl
                                                   have q7 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 x y) (Tropic.fork q3 1 (fun h => y) fun h => x)) (Tropic.fork q3 3
                                                     (fun h => Tropic.Op.sub q3 t x) (Tropic.fork q3 4 (fun h => t) fun h => q4)) }) 4 t 13 rfl rfl
                                                   have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 t x)
                                                   have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 5 q4 13 rfl rfl) y _ (@Tropic.spot_intro q3 _ 1 y 13 rfl rfl) t _ q7 (@Tropic.Op.subRow q3 t y))
                                                   have q10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 1 y 13 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 x y)
                                                   have q11 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                   have q12 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 x y) (Tropic.fork q3 1 (fun h => y) fun h => x)) (Tropic.fork q3 3
                                                     (fun h => Tropic.Op.sub q3 t x) (Tropic.fork q3 4 (fun h => t) fun h => q4)) }) 0 (Tropic.Op.sub q3 x y) 13 rfl rfl
                                                   have q13 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 x y)) (Tropic.Op.leSub q3 x y) h
                                                   have q14 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 t x)) (Tropic.Op.leSub q3 t x) qi1
                                                   have q15 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q12 q13) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))
                                                     (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q14)
                                                   have q16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q11) _ q15
                                                   have q19 := fun (q17 : Tropic.Good q3 true true q4) => Iff.mp (Iff.refl (¬t ≤ y)) qi2 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t y) q17)
                                                   have q20 := Tropic.Lin.finish q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 x y) (Tropic.fork q3 1 (fun h => y) fun h => x)) (Tropic.fork q3 3
                                                     (fun h => Tropic.Op.sub q3 t x) (Tropic.fork q3 4 (fun h => t) fun h => q4)) }) true q4 true (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro _ _ 5 _ 13 rfl rfl) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))))
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) q16 0 (@Tropic.checked q3 _ _ 13 rfl rfl) q19
                                                   have q21 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 0)) => q20
                                                   exact Classical.byContradiction q21)
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                   have q5 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1)) => have q4 := (Tropic.Step.sign_cover q3 (Tropic.Step.one q3) q1 :); (Tropic.Step.pos_one _ q4 :)
                                                   exact Classical.byContradiction q5)
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   have q3 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                   have q4 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 0)) => q1 (Tropic.Step.of_zero _ _ true q3)
                                                   exact Classical.byContradiction q4))
  mod := by intros; split <;> (first
                               | (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                  let q4 := Tropic.Step.one q3
                                  let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                  have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3
                                    (Scale.v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                  exact Classical.byContradiction q7)
                               | (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                  have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                  have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                  exact Classical.byContradiction q6))
  legal := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
                (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty t) J) ‹Plot x›)) (legal_auto 1 J) (legal_auto 0 J)

variable {d : Deck E}

set_option maxHeartbeats 4000000 in
theorem First.trace (h : d.First) (p : d.Plays) :
    G.res (Q 1000)⁻¹ ≤ (d.Vane spare plus).tr := by
  let Z := E.const (m := by (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                   let q4 := Tropic.Step.one q3
                   let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                   let q7 := Q 510000000
                   have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q7 true q6)
                   have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
                   have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v G))
                     (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                   exact Classical.byContradiction q12)) 1
  have z : Pale Z := by
    intro w; dsimp [Z,_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Player.Gain.open_on, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val]
    (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @And (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
        let q4 := Tropic.Step.one q3
        let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
        let q7 := Q 510000000
        have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q7 true q6)
        have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
        have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v G))
          (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
        have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q16 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) fun h => 2 }) 1 2 7 rfl rfl
        have q17 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) fun h => 2 }) 0 q4 7 rfl rfl
        have q18 := Tropic.Lin.rscale _ _ _ _ q16 _ _ q17 _ _ (Tropic.Op.castRow q3 2)
        have q19 := Tropic.Lin.ofZero q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) fun h => 2 }) true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2)))) (Tropic.Lin.rzNeg _ _ _ q18)
        have q21 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q3 2)
        have q23 := fun (q15 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) 2 q4) => have q20 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q15) 2 :);
          (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q3 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q19 _ q20) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q21 :)
        have q25 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) fun h => 2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
        have q27 := fun (q14 : ¬Scale.Mod G 2) => have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q17 (Classical.byContradiction q23) (Tropic.Step.cmp_z q3 (Scale.v G) 2 q4 q14) (Tropic.Mag.twoMark q3 (Scale.v G)) :);
          have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q16 q14 q10 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
        have q28 := Classical.byContradiction q27
        let q29 := (const E 2 q28).val w
        have q30 := @Obj.Stage.Eval.const _ κ C (E.V w) q29 q29 (Obj.stageOf q29 q29) _ (Classical.byContradiction q12)
        have q31 := Obj.Stage.Two.goal (Obj.Stage.Eval.within_iff q30 0 1)
        exact Obj.Stage.finish _ q31 q0)); intros; (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                    let q4 := Tropic.Step.one q3
                                                    let q5 := Tropic.Op.sub q3 q4 q4
                                                    have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q5) fun h => q4 }) 0 q5 5 rfl rfl
                                                    have q7 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q5) fun h => q4 }) 1 q4 5 rfl rfl
                                                    have q8 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q7 (Tropic.Op.subRow q3 q4 q4)
                                                    have q9 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                                    have q13 := fun (q11 : ¬Tropic.Good q3 true false q4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q11)
                                                    have q18 := fun (q1 : @Not (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 1))) => have q16 := (fun (q10 : Tropic.Good q3 true true q5) =>
                                                      have q14 := (@Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 1) (Tropic.Good q3 true true q5) (Tropic.Op.leSub q3 q4 q4) q10 :); have q15 := (@And.intro (@LE.le (NSA.Obj.El
                                                      (fixed ℝ)) _ 0 1) _ (Classical.byContradiction q13) q14 :); (q1 q15 :) :);
                                                      (Tropic.Lin.finish q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q5) fun h => q4 }) true q5 true (Tropic.Pack.spot (Nat.pow 5 0)) (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl)
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) q9 0
                                                         (@Tropic.checked q3 _ _ 5 rfl rfl) q16 :)
                                                    exact Classical.byContradiction q18)
  have x := p.tap_avg spare (h.mean p _ _) (d.cal_one) z
  have eq : (d.Vane spare plus).tr = (d.Vane spare plus).pair Z := by
    unfold Z; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.tr ((Vane d spare plus).val w) = Obj.Flag.pair ((Vane d spare plus).val w) (Obj.const (E.V w) (OfNat.ofNat (nat_lit 1)) (Classical.byContradiction fun (h : ¬Scale.Mod G
                 (OfNat.ofNat (nat_lit 1))) => (fun (h : ¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v G)
                 (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                 (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }))
                 (h_1 : ¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } false false
                 (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) =>
                 Tropic.Mag.finish { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v G)
                 (Tropic.Mag.forceOut { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := nat_lit 3, env := fun (h : ℕ) =>
                                                                                                                                               Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (Scale.v G)
                 (Scale.v G) (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow (nat_lit 3) (nat_lit 0)))
                 (Tropic.spot_intro { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := nat_lit 3, env := fun (h : ℕ) =>
                                                                                                                                             Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (nat_lit 0)
                 (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (nat_lit 3) (Eq.refl
                 (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl (nat_lit 3)))
                 (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow (nat_lit 3) (nat_lit 0)))
                 (Tropic.spot_intro { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := nat_lit 3, env := fun (h : ℕ) =>
                                                                                                                                             Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (nat_lit 0)
                 (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (nat_lit 3) (Eq.refl
                 (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl (nat_lit 3))) h h_1 Tropic.Pack.zero
                 (Tropic.Mag.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := nat_lit 3, env := fun (h : ℕ) =>
                                                                                                                                           Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (Scale.v G))
                 (Tropic.checked { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := nat_lit 3, env := fun (h : ℕ) =>
                                                                                                                                          Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 3) (nat_lit 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 3) (nat_lit 0))))) Tropic.Pack.zero) (nat_lit 3) (Eq.refl (nat_lit 3)) (Eq.refl true)))) h
                 (Tropic.Step.cmp_link { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v G) (Q (OfNat.ofNat (nat_lit 510000000)))
                 (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) tall ((fun
                 (h : ¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } true true (Q (OfNat.ofNat (nat_lit 510000000))))
                 (h_1 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } false false (Q (OfNat.ofNat (nat_lit 510000000)))) => h
                 (Tropic.Step.of_zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q (OfNat.ofNat (nat_lit 510000000))) true h_1))
                 ((Tropic.Op.ltNot { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                 (Q (OfNat.ofNat (nat_lit 510000000)))).mp (Q_large (OfNat.ofNat (nat_lit 510000000))).left))))) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                  let q4 := Tropic.Step.one q3
                  let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                  let q7 := Q 510000000
                  have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q7 true q6)
                  have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
                  have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v G))
                    (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                  have q13 := Classical.byContradiction q12
                  have q14 := @id (∀ (w : NSA.Obj.El E.Ω), Obj.Flag.tr ((Vane d spare plus).val w) = Obj.Flag.pair ((Vane d spare plus).val w) ((const E 1 q13).val w)) q0
                  exact Stat.same (@Ray.stat_tr G κ C E (Vane d spare plus)) (@Ray.stat_pair G κ C E _ _) q14)); intro w; 
                                (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → x = x * 1 from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1
                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                    let q4 := Tropic.Step.one q3
                                    let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                    let q7 := Q 510000000
                                    have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _))
                                      (Tropic.Step.of_zero q3 q7 true q6)
                                    have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
                                    have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5
                                      (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                                    let q13 := (Vane d spare plus).val w
                                    have q14 := @Obj.Stage.Eval.const _ κ C (E.V w) q13 q13 (Obj.stageOf q13 q13) _ (Classical.byContradiction q12)
                                    have q15 := Obj.Stage.Eval.pair (@Obj.Stage.Eval.x G κ C _ _ _ _) q14
                                    have q16 := Obj.Stage.eq (@Obj.Stage.Eval.tr G κ C _ _ _ _ _ _ (@Obj.Stage.Eval.x G κ C _ _ _ _)) q15
                                    exact Obj.Stage.finish _ q16 q0)); simp
  have k : 2 * G.res (Q 1000)⁻¹ ≤ ravg (fun i => d.tap (ipair spare i) plus Z) := by
    (suffices q0 : ∀ (i : NSA.Obj.El Bank), 2 * Scale.res G (Q 1000)⁻¹ ≤ tap d (ipair spare i) plus Z from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @Scale.Small.testable _ _ (@instSmallBankOfDeep _ qi1)
        have q2 := instHFiniteHFin N
        have q3 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Bank)) q1
        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q5 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q3) (2 * Scale.res G (Q 1000)⁻¹) rfl
        have q11 := instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
        have q17 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El Bank) (q8 : Plot q7) => have q10 := (fun (q9 : NSA.Obj.El q6.obj) => @ipair._proof_1 Bit Bank spare (q7 q9) :); have q12 := (@legal_auto _ _ _ q11 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) spare) q6 :); have q13 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q12 q8 :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_tap _ qi1 κ C E d q6) (fun i => ipair spare
          (q7 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q13) :); have q15 := (Plot.app q14 (@legal_auto _ _ _ (instAllLegalEl Bit) plus q6) :); have q16 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q6 :); (Plot.app q15 q16 :)
        have q18 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => tap d
          (ipair spare i) plus Z) q17
        have q19 := @instModMassMeasure Bank G (HDist.unif Bank)
        have q20 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) ravg (instSummatorRElReval (HDist.measure (HDist.unif Bank))) (fun i => tap d (ipair spare i) plus Z) q18
        have q21 := @instSupportSupp Bank (HDist.measure (HDist.unif Bank))
        have q22 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q3 q19 _ q21
        have q23 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q5 q20 True.intro q0))
    intro i
    unfold Z; (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1
               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               let q3 := (Q 1000)⁻¹
               let q4 := Scale.res G q3
               let q5 := ipair spare i
               have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
               let q9 := Tropic.Step.one q8
               let q10 : (Tropic.Basis q8) := { base := 3, env := fun h => q9 }
               let q12 := Q 510000000
               let q13 := Tropic.Step.zero q8
               have q15 := fun (q11 : Tropic.Good q8 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8 q13 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q12 true q11)
               have q16 := Tropic.Step.cmp_link q8 (Scale.v G) q12 q9 (@tall _ qi1) q15
               have q18 := fun (q6 : ¬Scale.Mod G 1) => have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q10 0 q9 3 rfl rfl) _ _ (Tropic.spot_intro q8 q10 0 q9 3 rfl rfl) q6 q16 _ (Tropic.Mag.zero q8 q10 (Scale.v G))
                 (@Tropic.checked q8 q10 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q17 :)
               have q19 := Classical.byContradiction q18
               let q20 := tap d q5 plus (const E 1 q19)
               let q21 := Scale.v locPrice
               let q24 := Q 100
               have q26 := fun (q23 : Tropic.Good q8 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q8 true true q24) (Tropic.Op.ltNot q8 q13 q24) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q24 true q23)
               have q27 := Tropic.Step.cmp_link q8 q21 q24 q9 (@And.right _ _ (@QS_cmp _)) q26
               have q28 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 510000000 rfl
               let q29 := Q 503500000
               have q30 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q12 q9) (@Iff.refl _) (Q_gap q28)
               have q31 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q29 (Scale.v G)) q24) (Q 1000))
               have q32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
               let q33 := Scale.R.val (Scale.res G q21)
               let q34 := q21 - q33
               let q35 := Tropic.Step.cost q8 q33
               let q36 := Ray.energy (X d q5 plus)
               let q37 := Scale.R.val q36
               have q38 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
               let q39 := Scale.R.val (burn (X d q5 plus) clip)
               have q40 := _root_.OAI.NumberTheory.RankCircuits.NSA.Scale.mod_one G
               let q41 := q3 - Scale.R.val q4
               let q42 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q39
               let q43 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q37
               let q44 := Scale.R.val (Scale.res G δ)
               let q45 := @Tropic.Basis.mk q8 (nat_lit 51) (@Tropic.fork q8 (nat_lit 13) (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q34) (Tropic.fork q8 1 (fun h => q9) fun h => q35)) (Tropic.fork q8 4 (Tropic.fork q8 3
                 (fun h => q33) fun h => q12) (Tropic.fork q8 5 (fun h => q21) fun h => Q 1000))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 (Q 1000)) (Tropic.fork q8 8 (fun h => q29) fun h =>
                 Tropic.Step.cost q8 q29)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => 2) fun h => Tropic.Op.sub q8 2 q21) (Tropic.fork q8 12 (fun h => q37) fun h => q3)))) (@Tropic.fork q8 (nat_lit 20) (@Tropic.fork q8 (nat_lit 16)
                 (@Tropic.fork q8 (nat_lit 14) (fun (x50 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val q4)) (@Tropic.fork q8 (nat_lit 15) (fun h => Scale.R.val q4)
                 (fun (x50 : ℕ) => @Tropic.Op.sub q8 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val q4)) (Scale.R.val q20)))) (@Tropic.fork q8 (nat_lit 18) (@Tropic.fork q8
                 (nat_lit 17) (fun h => Scale.R.val q20) (fun (x50 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 4) q39)) (Tropic.fork q8 19 (fun h => q39) fun h => Scale.R.val
                 (tap d q5 plus (const E 1 q40)) + Scale.R.val (4 * burn (X d q5 plus) clip)))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => Tropic.Op.sub q8 q37 (Scale.R.val (tap d q5 plus
                 (const E 1 q40)) + Scale.R.val (4 * burn (X d q5 plus) clip))) fun h => q41) (Tropic.fork q8 23 (fun h => q42) fun h => q13)) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => q43) fun h => Tropic.Step.cost q8 q44)
                 (Tropic.fork q8 27 (fun h => q44) fun h => δ - q44)))))
               have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 4 q12 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.rightMark _ _ _ _ q32)
               have q47 := Tropic.checked q8 q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))) 51 rfl rfl
               have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 4 q12 51 rfl rfl) q30 q27 _ q46 q47
               have q50 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q8 q45 _ (@Tropic.Lin.rscale q8 q45 _ _ (@Tropic.spot_intro q8 q45 10 _ 51 rfl rfl) q9 _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) 1 2
                 (@Tropic.Op.castRow q8 2)) _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 11 _ 51 rfl rfl) q21 _ (Tropic.spot_intro q8 q45 5 q21 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 10 _ 51 rfl rfl)
                 (@Tropic.Op.subRow q8 _ q21)))
               have q52 := Tropic.spot_intro q8 q45 11 (Tropic.Op.sub q8 2 q21) 51 rfl rfl
               have q53 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 q21)) (Tropic.Op.leSub q8 2 q21) (Scale.two_le (QS 100))
               have q56 := fun (q49 : ¬Tropic.Promo q8 true q9 q21) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 5 q21 51 rfl rfl) q49 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 51 5))) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q52 q53) :);
                 (Tropic.Lin.finish q8 q45 true q9 true (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                    (Nat.pow 51 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 51 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q54) 1
                    (@Tropic.checked q8 q45 _ 51 rfl rfl) (Tropic.Step.pos_one q8) :)
               have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
               let q58 := Tropic.Step.two q8
               have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 5 q21 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q58 _ _ q57 q27)
                 (@Tropic.Mag.rightMark q8 _ _ q24 (Tropic.Mag.leftMark _ _ _ _ q31))
               have q61 := Tropic.spot_intro q8 q45 7 (Tropic.Step.cost q8 (Q 1000)) 51 rfl rfl
               have q62 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 100) 1000 rfl)
               have q63 := @Iff.mp _ (¬Tropic.Cmp q8 q24 (Q 1000) q9) (@Iff.refl _) q62
               have q64 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q29 (Scale.v G)) q24) (Q 1000))
               have q65 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q45 6 (Q 1000) 51 rfl rfl) _ _ q61 (Tropic.Step.cost_lb q8 (Q 1000)) (Tropic.Step.cmp_z _ _ _ _ q63) q64
               have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q45 _ _ _ (@Tropic.spot_intro q8 q45 7 _ 51 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ q31)) _ q65
               have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q45 _ _ (@Tropic.Mag.ofOne q8 q45 _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl))) _ q66
               have q68 := Tropic.checked q8 q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1))
                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))))))) 51 rfl rfl
               have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 6 (Q 1000) 51 rfl rfl) q63 q27 _ q67 q68
               have q71 := @Nat.le_of_ble_eq_true (Nat.succ 1000) 503500000 rfl
               have q72 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 1000) q29 q9) (@Iff.refl _) (Q_gap q71)
               have q73 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q45 8 q29 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 9 _ 51 rfl rfl) (Tropic.Step.cost_lb q8 q29) (Tropic.Step.cmp_z _ _ _ _ q72) q64
               have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q45 _ q29 _ (@Tropic.spot_intro q8 q45 9 _ 51 rfl rfl) (@Tropic.Mag.leftMark q8 _ q29 _ q32)) _ q73
               have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q45 _ _ (@Tropic.Mag.ofOne q8 q45 _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl))) _ q74
               have q76 := Tropic.checked q8 q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1))
                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))))))) 51 rfl rfl
               have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 8 q29 51 rfl rfl) q72 q27 _ q75 q76
               have q79 := fun (q22 : ¬Tropic.Cmp q8 (Scale.v G) q21 q9) => have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 5 q21 51 rfl rfl) q22 q27 _ q59
                 (@Tropic.checked q8 q45 _ 51 rfl rfl) :); have q70 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q60) q69 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q77) :)
               have q80 := Tropic.Op.impApp _ _ (@Scale.res_approx G q21) (Classical.byContradiction q79)
               have q81 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q34) (@Iff.refl _) q80
               have q83 := Tropic.Lin.ofZero _ _ false q33 _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q34 _ (@Tropic.spot_intro q8 q45 0 q34 51 rfl rfl) q33 _ (Tropic.spot_intro q8 q45 3 q33 51 rfl rfl) q21 _
                 (Tropic.spot_intro q8 q45 5 q21 51 rfl rfl) (@Tropic.Op.subRow q8 q21 q33)))
               have q85 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q13)
               have q86 := Tropic.Lin.ofGood _ _ _ q42 _ _ _ (Tropic.spot_intro q8 q45 24 q13 51 rfl rfl) q85
               have q88 := Tropic.spot_intro q8 q45 26 (Tropic.Step.cost q8 q44) 51 rfl rfl
               have q89 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Q 1000) q44) q24)
               have q90 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q89)
               have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q45 _ _ (@Tropic.Mag.ofOne q8 q45 _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q88 q90)
               have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 4 q12 51 rfl rfl) q30 q27 _ (@Tropic.Mag.weak q8 q45 _ _ q12 _
                 (Tropic.spot_intro q8 q45 4 q12 51 rfl rfl) q9 _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q30) (@Tropic.Mag.rightMark q8 _ q29 _ (@Tropic.Mag.rootMark q8 _))) q47
               have q97 := Tropic.spot_intro q8 q45 9 (Tropic.Step.cost q8 q29) 51 rfl rfl
               have q98 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 q29 (Scale.v G))
               have q99 := Tropic.Mag.marked _ _ _ _ _ q97 (Tropic.Mag.leftMark _ _ _ _ q98)
               have q100 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q29 (Scale.v G))
               have q101 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q45 8 q29 51 rfl rfl) _ _ q97 (Tropic.Step.cost_lb q8 q29) (Tropic.Step.cmp_z _ _ _ _ q72) q100
               have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q45 _ _ (@Tropic.Mag.ofOne q8 q45 _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q99 _ q101)
               have q105 := fun (q95 : ¬Tropic.Cmp q8 (Scale.v G) q29 q9) => have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 8 q29 51 rfl rfl) q95 q27 _ q102 q76 :);
                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q103) :)
               have q106 := Tropic.Op.impApp _ _ (@Scale.res_approx G δ) (Classical.byContradiction q105)
               have q107 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 (δ - q44)) (@Iff.refl _) q106
               have q109 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 8 q29 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q27
               have q112 := fun (q94 : Tropic.Promo q8 true q29 (δ - q44)) => have q108 := (Tropic.Step.cmp_link _ q58 _ _ (Tropic.Step.promo_cmp _ _ _ _ q94) (Tropic.Step.cmp_z _ _ _ _ q72) :); have q110 := (Tropic.Mag.weak _ _ _ q58 _ _
                 (Tropic.spot_intro q8 q45 8 q29 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 28 (δ - q44) 51 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q94) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Mag.twoMark q8 (Scale.v G)) :);
                 have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 28 (δ - q44) 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) q107 q108 _ (Tropic.Mag.plus _ _ _ _ q109 _ q110)
                 (@Tropic.checked q8 q45 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :)
               have q113 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 28 (δ - q44) 51 rfl rfl) q112
               have q117 := fun (q92 : ¬Tropic.Promo q8 true q29 q44) => have q93 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 27 q44 51 rfl rfl) q92 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 51 27))) q93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28))) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q45 _ q29 _ (@Tropic.Lin.radd q8 q45 _ _
                 (@Tropic.spot_intro q8 q45 28 _ 51 rfl rfl) q44 _ (Tropic.spot_intro q8 q45 27 q44 51 rfl rfl) q29 _ (Tropic.spot_intro q8 q45 8 q29 51 rfl rfl) (@Tropic.Op.subRow q8 q29 q44))) _ q114 :);
                 (Tropic.Lin.finish q8 q45 true q29 true (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.spot_intro q8 q45 8 q29 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 28))
                    (Tropic.Pack.spot (Nat.pow 51 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 27))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 51 28))))) q115 0 (@Tropic.checked q8 q45 _ 51 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q13 q29) (@And.left _ _ (@Q_large _))) :)
               have q118 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q117)
               have q119 := Tropic.Step.cmp_link _ q58 _ _ q118 (Tropic.Step.cmp_z _ _ _ _ q72)
               have q120 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Q 1000) q44) q24)
               have q121 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q45 27 q44 51 rfl rfl) _ _ q88 (Tropic.Step.cost_lb q8 q44) q119 q120
               have q122 := Tropic.Mag.plus _ _ _ _ q121 _ (@Tropic.Mag.weak q8 q45 _ q58 q29 _ (Tropic.spot_intro q8 q45 8 q29 51 rfl rfl) q44 _ (Tropic.spot_intro q8 q45 27 q44 51 rfl rfl) q118 (Tropic.Step.cmp_z _ _ _ _ q72) q120)
               have q123 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 8 q29 51 rfl rfl) q72 q27 _ (Tropic.Mag.plus _ _ _ _ q91 _ q122) (@Tropic.checked q8 q45 _ 51 rfl rfl)
               have q126 := fun (q124 : Tropic.Cmp q8 q44 q9 q39) => Iff.mp (@Iff.refl _) (@tail _ qi1 _ _ _ _ h q5) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q124)
               have q128 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q8 q45 _ _ (@Tropic.spot_intro q8 q45 14 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 15 _ 51 rfl rfl) 1 2 (@Tropic.Op.scaleMul q8 _ _ _ 1 2 rfl
                 (@Tropic.Op.castRow q8 2)))
               have q129 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q8 q45 _ _ (@Tropic.spot_intro q8 q45 18 _ 51 rfl rfl) q39 _ (Tropic.spot_intro q8 q45 19 q39 51 rfl rfl) 1 4 (@Tropic.Op.scaleMul q8 _ q39 _ 1 4 rfl
                 (@Tropic.Op.castRow q8 4)))
               have q130 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 16 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 17 _ 51 rfl rfl) _ _
                 (@Tropic.spot_intro q8 q45 14 _ 51 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ q129
               have q131 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q41 _ (@Tropic.spot_intro q8 q45 22 q41 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 15 _ 51 rfl rfl) q3 _
                 (@Tropic.spot_intro q8 q45 13 q3 51 rfl rfl) (@Tropic.Op.subRow q8 q3 _))) 2
               have q132 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q42 _ (Tropic.spot_intro q8 q45 23 q42 51 rfl rfl) q39 _ (Tropic.spot_intro q8 q45 19 q39 51 rfl rfl) q13 _
                 (Tropic.spot_intro q8 q45 24 q13 51 rfl rfl) (@Tropic.Op.subRow q8 q13 q39))) 4
               have q133 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q45 _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 17 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 18 _ 51 rfl rfl) _ _
                 (@Tropic.spot_intro q8 q45 20 _ 51 rfl rfl) rfl) _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 21 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 20 _ 51 rfl rfl) q37 _ (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl)
                 (@Tropic.Op.subRow q8 q37 _))) _ (Tropic.Lin.rzPlus _ _ _ q131 _ q132)
               have q134 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q128 _ q130) _ q133
               have q135 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q13)
               have q136 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro q8 q45 24 q13 51 rfl rfl) q135
               have q137 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))) q136 4
               have q144 := Tropic.spot_intro q8 q45 21 (Tropic.Op.sub q8 q37 (Scale.R.val (tap d q5 plus (const E 1 q40)) + Scale.R.val (4 * burn (X d q5 plus) clip))) 51 rfl rfl
               have q145 := @Iff.mp (q37 ≤ Scale.R.val (tap d q5 plus (const E 1 q40) + 4 * burn (X d q5 plus) clip)) (Tropic.Good q8 true true (Tropic.Op.sub q8 q37 (Scale.R.val (tap d q5 plus (const E 1 q40)) + Scale.R.val (4 * burn
                 (X d q5 plus) clip)))) (@Tropic.Op.leSub q8 q37 _) (@Iff.mp _ _ (@RTrop.le G q36 _) (@tap_one G qi1 κ C E d q5))
               have q147 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl)
               have q148 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q147) 2
               have q151 := fun (q149 : ¬Grow (price G) 1 q36) => @Iff.mp _ (¬¬Grow (price G) 1 q36) (@Iff.refl _) (@low _ qi1 _ _ _ _ h q5) (@Iff.mpr _ _ (@Iff.refl _) q149)
               have q152 := @Iff.mp _ (Tropic.Cmp q8 q33 q9 q37) (@RTrop.grow G (price G) 1 q36) (Classical.byContradiction q151)
               have q153 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q147)
               have q163 := fun (q161 : Tropic.Good q8 false false q35) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q161)
               have q177 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q147) 2
               have q178 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 6 (Q 1000) 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q27
               have q179 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q45 _ _ (@Tropic.Mag.negUnit q8 q45 _ (@Tropic.Mag.ofInv q8 q45 _ _ (Tropic.spot_intro q8 q45 6 (Q 1000) 51 rfl rfl) q3 _
                 (Tropic.spot_intro q8 q45 13 q3 51 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q63)))) _ q178
               have q181 := fun (q176 : ¬Tropic.Cmp q8 (Scale.v G) q3 q9) => have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 13 q3 51 rfl rfl) q176 q27 _
                 (Tropic.Mag.plus _ _ _ _ q177 _ q179) (@Tropic.checked q8 q45 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q180 :)
               have q182 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q181)
               have q183 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q41) (@Iff.refl _) q182
               have q188 := fun (q186 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q37) => Tropic.Step.cmp_link _ _ _ _ q152 q27 (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q37) q186)
               have q189 := Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q36) (Iff.mpr (@Iff.refl _) q188)
               have q191 := fun (q185 : ¬Tropic.Cmp q8 (Scale.v G) q9 q43) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q43) (@Iff.refl _) q189 (@Iff.mpr _ _ (@Iff.refl _) q185)
               have q192 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 25 q43 51 rfl rfl) (Classical.byContradiction q191) q27 (Tropic.Mag.rootMark q8 (Scale.v G))
               have q195 := Tropic.Lin.ofZero _ _ false q43 _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q43 _ (Tropic.spot_intro q8 q45 25 q43 51 rfl rfl) q37 _ (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) q13 _
                 (Tropic.spot_intro q8 q45 24 q13 51 rfl rfl) (@Tropic.Op.subRow q8 q13 q37)))
               have q196 := Tropic.Lin.ofGood _ _ false q43 true _ _ (Tropic.spot_intro q8 q45 24 q13 51 rfl rfl) rfl
               have q199 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q191) q27
               have q201 := fun (q194 : ¬Tropic.Cmp q8 q58 q43 q37) => have q197 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) q194 :); have q198 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 51 24))) q196 (Tropic.Pack.spot (Nat.pow 51 12)) q197 :); (Tropic.Lin.finish q8 q45 false q43 true (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.spot_intro q8 q45 25 q43 51 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.spot (Nat.pow 51 12)))
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24)))
                                                                                                         (Tropic.Pack.spot (Nat.pow 51 12)))) (Tropic.Lin.plus _ _ _ _ _ q195 _ q198) 0 (@Tropic.checked q8 q45 _ 51 rfl rfl) q199 :)
               have q202 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 25 q43 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) (Classical.byContradiction q201) q199 (Tropic.Mag.twoMark q8 (Scale.v G))
               have q205 := fun (q175 : Tropic.Promo q8 false q37 q41) => have q184 := (Tropic.Step.cmp_link _ q58 _ _ (Tropic.Step.promo_cmp _ _ _ _ q175) (Tropic.Step.cmp_link _ _ _ _ q152 q27) :);
                 have q193 := (Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 22 q41 51 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q175) (Tropic.Step.cmp_link _ _ _ _ q152 q27)
                 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q203 := (Tropic.Mag.plus _ _ _ _ q192 _ (Tropic.Mag.plus _ _ _ _ q193 _ q202) :); have q204 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 22 q41 51 rfl rfl) _ _
                 (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) q183 q184 _ q203 (@Tropic.checked q8 q45 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q204 :)
               have q206 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 22 q41 51 rfl rfl) q205
               have q207 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 22)) q206 2
               have q212 := @Iff.mp _ (Tropic.Good q8 true false q37) (@RTrop.le G 0 q36) (@Ray.energy_nonneg G κ C E (X d q5 plus))
               have q214 := fun (q211 : Tropic.Good q8 true true q37) => Tropic.Step.cmp_link _ _ _ _ q152 q27 (Tropic.Step.sign_zero _ _ q212 q211)
               have q229 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 5 q21 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q58 _ _ q57 q27)
                 (Tropic.Mag.rootMark q8 q24)
               have q256 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q45 _ _ q147) _ (@Tropic.Mag.plus q8 q45 _ _ (@Tropic.Mag.marked q8 q45 _ _ _ q61 (@Tropic.Mag.leftMark q8 _ _ q44 (Tropic.Mag.leftMark _ _ _ _ q89))) _
                 (@Tropic.Mag.weak q8 q45 _ q58 _ _ (Tropic.spot_intro q8 q45 6 (Q 1000) 51 rfl rfl) _ _ q61 (Tropic.Step.cost_lb q8 (Q 1000)) (Tropic.Step.cmp_z _ _ _ _ q63) q120))
               have q257 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 6 (Q 1000) 51 rfl rfl) q63 q27 _ q256 q68
               have q272 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q147)
               have q273 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q8 q45 2 q35 51 rfl rfl)
               have q275 := Tropic.checked q8 q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.spot (Nat.pow 51 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))))) 51 rfl rfl
               have q277 := fun (q1 : ¬2 * q4 ≤ q20) => have q140 := (fun (q138 : @Not (@Tropic.Good q8 true false (@Tropic.Op.sub q8 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2)
                 (Scale.R.val q4)) (Scale.R.val q20)))) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q20) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 _ _) (@Tropic.Step.sign_cover q8 _ q138))) :); have q141 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _
                 (@Tropic.spot_intro q8 q45 16 _ 51 rfl rfl) (Classical.byContradiction q140) :); have q142 := (Tropic.Lin.plus _ _ _ _ _ q137 (Tropic.Pack.spot (Nat.pow 51 16)) q141 :); have q143 := (Tropic.Lin.plus _ _ _ _ _
                 (Tropic.Lin.ofZero _ _ true q37 _ q134) _ q142 :); have q227 := (fun (q154 : Tropic.Cmp q8 q58 q35 q9) => have q164 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 2 q35 51 rfl rfl) _ _
                 (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) q154 q163 (Tropic.Mag.twoMark q8 q24) :); have q165 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q45 2 q35 51 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q153 _ q164)
                 (@Tropic.checked q8 q45 _ 51 rfl rfl) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) q152 q27 q165 :); have q171 := (fun
                 (q160 : Tropic.Cmp q8 q58 q37 q3) => have q167 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 13 q3 51 rfl rfl) q160 (Tropic.Step.cmp_link _ _ _ _ q152 q27)
                 (Tropic.Mag.twoMark q8 q24) :); have q168 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q45 q24 _ (@Tropic.Mag.negUnit q8 q45 _ (@Tropic.Mag.ofInv q8 q45 _ _ (Tropic.spot_intro q8 q45 6 (Q 1000) 51 rfl rfl) q3 _
                 (Tropic.spot_intro q8 q45 13 q3 51 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q63)))) _ q167 :); have q169 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q148 _ q166) _ q168 :);
                 have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 6 (Q 1000) 51 rfl rfl) q63 q27 _ q169 (@Tropic.checked q8 q45 _ 51 rfl rfl) :);
                 (Tropic.Mag.finish _ _ q170 :) :); have q172 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q45 13 q3 51 rfl rfl) q171 :); have q173 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 51 13))) q172 2 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q144 q145) _ q173 :); have q216 := (fun
                 (q159 : ¬Tropic.Promo q8 false q37 q42) => have q208 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 23 q42 51 rfl rfl) q159 :); have q209 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                 (Nat.pow 51 23)) q208 4 :); have q210 := (Tropic.Lin.plus _ _ _ _ _ q174 _ (Tropic.Lin.plus _ _ _ _ _ q207 _ q209) :); (Tropic.Lin.finish q8 q45 true q37 true (Tropic.Pack.spot (Nat.pow 51 12))
                 (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 14)) 1)
                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 17)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                 (Nat.pow 51 19)) 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 20))))
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))))) 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 51 24))) 4) (Tropic.Pack.spot (Nat.pow 51 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 51 13))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 22)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 23)) 4)))) (Tropic.Lin.plus _ _ _ _ _ q143 _ q210) 0
                 (@Tropic.checked q8 q45 _ 51 rfl rfl) q214 :) :); have q217 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q216) :); have q219 := (fun (q155 : ¬Tropic.Cmp q8 q58 q42 q39) =>
                 have q156 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q45 19 q39 51 rfl rfl) q155 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 24)) q86 (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 51 19))) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q45 _ q42 _ (@Tropic.Lin.radd q8 q45 q42 _ (Tropic.spot_intro q8 q45 23 q42 51 rfl rfl) q39 _
                 (Tropic.spot_intro q8 q45 19 q39 51 rfl rfl) q13 _ (Tropic.spot_intro q8 q45 24 q13 51 rfl rfl) (@Tropic.Op.subRow q8 q13 q39))) _ q157 :); (Tropic.Lin.finish q8 q45 true q42 false (Tropic.Pack.spot (Nat.pow 51 23))
                 (Tropic.spot_intro q8 q45 23 q42 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 51 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))) q158 0 (@Tropic.checked q8 q45 _ 51 rfl rfl) q217 :) :);
                 have q220 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q216) :); have q221 := (Tropic.Step.cmp_link _ q58 _ _ q220 (Tropic.Step.cmp_link _ _ _ _ q152 q27) :); have q222 := (Tropic.Step.cmp_link _ _ _ _
                 (Classical.byContradiction q219) q221 :); have q223 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q45 2 q35 51 rfl rfl) _ (@Tropic.Mag.plus q8 q45 q44 _ (@Tropic.Mag.ofUnit q8 q45 q44 _
                 (Tropic.Mag.negUnit _ _ _ q147)) _ (@Tropic.Mag.weak q8 q45 q44 q58 q35 _ (Tropic.spot_intro q8 q45 2 q35 51 rfl rfl) q9 _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) q154 q163 (@Tropic.Mag.twoMark q8 q44)))
                 (@Tropic.checked q8 q45 _ 51 rfl rfl) :); have q224 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) q152 q27 q223 :);
                 have q225 := (Tropic.Mag.plus _ _ _ _ q224 _ (@Tropic.Mag.plus q8 q45 q44 _ (@Tropic.Mag.weak q8 q45 q44 q58 q37 _ (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) q42 _ (Tropic.spot_intro q8 q45 23 q42 51 rfl rfl) q220
                 (Tropic.Step.cmp_link _ _ _ _ q152 q27) (@Tropic.Mag.twoMark q8 q44)) _ (@Tropic.Mag.weak q8 q45 q44 q58 q42 _ (Tropic.spot_intro q8 q45 23 q42 51 rfl rfl) q39 _ (Tropic.spot_intro q8 q45 19 q39 51 rfl rfl)
                 (Classical.byContradiction q219) q221 (@Tropic.Mag.twoMark q8 q44))) :); have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 19 q39 51 rfl rfl) _ _
                 (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) q126 q222 _ q225 (@Tropic.checked q8 q45 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q226 :) :); have q228 := (Tropic.Mag.weak _ _ _ q58 _ _
                 (Tropic.spot_intro q8 q45 2 q35 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 3 q33 51 rfl rfl) (Tropic.Step.cost_ub _ _ q227) q163 (Tropic.Mag.twoMark q8 q24) :); have q230 := (Tropic.Step.cmp_link _ q58 _ _
                 (Tropic.Step.cost_ub _ _ q227) q163 :); have q265 := (fun (q84 : Tropic.Cmp q8 q58 q33 q21) => have q231 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 3 q33 51 rfl rfl) _ _
                 (Tropic.spot_intro q8 q45 5 q21 51 rfl rfl) q84 q230 (Tropic.Mag.twoMark q8 q24) :); have q232 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q153 _ q228) _ (Tropic.Mag.plus _ _ _ _ q229 _ q231) :);
                 have q233 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q45 2 q35 51 rfl rfl) _ q232 (@Tropic.checked q8 q45 _ 51 rfl rfl) :); have q234 := (Tropic.Mag.weak _ _ _ _ _ _
                 (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) q152 q27 q233 :); have q239 := (fun (q146 : Tropic.Cmp q8 q58 q37 q3) => have q235 := (Tropic.Mag.weak _ _ _ _ _ _
                 (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 13 q3 51 rfl rfl) q146 (Tropic.Step.cmp_link _ _ _ _ q152 q27) (Tropic.Mag.twoMark q8 q24) :); have q236 := (Tropic.Mag.plus _ _ _ _
                 (@Tropic.Mag.ofUnit q8 q45 q24 _ (@Tropic.Mag.negUnit q8 q45 _ (@Tropic.Mag.ofInv q8 q45 _ _ (Tropic.spot_intro q8 q45 6 (Q 1000) 51 rfl rfl) q3 _ (Tropic.spot_intro q8 q45 13 q3 51 rfl rfl) rfl
                 (Tropic.Step.cmp_z _ _ _ _ q63)))) _ q235 :); have q237 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q148 _ q234) _ q236 :); have q238 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 6 (Q 1000) 51 rfl rfl) q63 q27 _ q237 (@Tropic.checked q8 q45 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q238 :) :);
                 have q240 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q45 13 q3 51 rfl rfl) q239 :); have q241 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))) q240 2 :);
                 have q242 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q144 q145) _ q241 :); have q247 := (fun (q127 : ¬Tropic.Promo q8 false q37 q42) =>
                 have q243 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 23 q42 51 rfl rfl) q127 :); have q244 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 23)) q243 4 :);
                 have q245 := (Tropic.Lin.plus _ _ _ _ _ q242 _ (Tropic.Lin.plus _ _ _ _ _ q207 _ q244) :); (Tropic.Lin.finish q8 q45 true q37 true (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl)
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                 (Nat.pow 51 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14)))))
                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 19)) 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 51 22)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23))
                 (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))))) 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))) 4) (Tropic.Pack.spot
                 (Nat.pow 51 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                 (Tropic.Pack.spot (Nat.pow 51 22)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 23)) 4)))) (Tropic.Lin.plus _ _ _ _ _ q143 _ q245) 0 (@Tropic.checked q8 q45 _ 51 rfl rfl) q214 :) :);
                 have q248 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q247) :); have q249 := (Tropic.Step.cmp_link _ q58 _ _ q248 (Tropic.Step.cmp_link _ _ _ _ q152 q27) :); have q250 := (Tropic.Mag.plus _ _ _ _
                 (@Tropic.Mag.weak q8 q45 _ q24 q21 _ (Tropic.spot_intro q8 q45 5 q21 51 rfl rfl) q9 _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q58 _ _ q57 q27)
                 (@Tropic.Mag.rightMark q8 _ _ q24 q89)) _ (@Tropic.Mag.weak q8 q45 _ q58 q33 _ (Tropic.spot_intro q8 q45 3 q33 51 rfl rfl) q21 _ (Tropic.spot_intro q8 q45 5 q21 51 rfl rfl) q84 q230 q120) :);
                 have q251 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q45 _ _ (@Tropic.Mag.ofUnit q8 q45 _ _ (Tropic.Mag.negUnit _ _ _ q147)) _ (@Tropic.Mag.weak q8 q45 _ q58 q35 _ (Tropic.spot_intro q8 q45 2 q35 51 rfl rfl) q33 _
                 (Tropic.spot_intro q8 q45 3 q33 51 rfl rfl) (Tropic.Step.cost_ub _ _ q227) q163 q120)) _ q250 :); have q252 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q45 2 q35 51 rfl rfl) _ q251
                 (@Tropic.checked q8 q45 _ 51 rfl rfl) :); have q253 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) q152 q27 q252 :); have q259 := (fun
                 (q87 : Tropic.Cmp q8 q58 q42 q39) => have q254 := (Tropic.Mag.plus _ _ _ _ q253 _ (@Tropic.Mag.plus q8 q45 _ _ (@Tropic.Mag.weak q8 q45 _ q58 q37 _ (Tropic.spot_intro q8 q45 12 q37 51 rfl rfl) q42 _
                 (Tropic.spot_intro q8 q45 23 q42 51 rfl rfl) q248 (Tropic.Step.cmp_link _ _ _ _ q152 q27) q120) _ (@Tropic.Mag.weak q8 q45 _ q58 q42 _ (Tropic.spot_intro q8 q45 23 q42 51 rfl rfl) q39 _
                 (Tropic.spot_intro q8 q45 19 q39 51 rfl rfl) q87 q249 q120)) :); have q255 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 19 q39 51 rfl rfl) _ _ (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) q126
                 (Tropic.Step.cmp_link _ _ _ _ q87 q249) _ q254 (@Tropic.checked q8 q45 _ 51 rfl rfl) :); have q258 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q123 q255) q257 :); (Tropic.Mag.finish _ _ q258 :) :);
                 have q260 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q45 19 q39 51 rfl rfl) q259 :); have q261 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 24)) q86 (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 51 19))) q260 :); have q262 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q45 _ q42 _ (@Tropic.Lin.radd q8 q45 q42 _ (Tropic.spot_intro q8 q45 23 q42 51 rfl rfl) q39 _
                 (@Tropic.spot_intro q8 q45 19 q39 51 rfl rfl) q13 _ (@Tropic.spot_intro q8 q45 24 q13 51 rfl rfl) (@Tropic.Op.subRow q8 q13 q39))) _ q261 :); have q263 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q247) :);
                 (Tropic.Lin.finish q8 q45 true q42 false (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.spot_intro q8 q45 23 q42 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23))
                 (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))) q262 0
                 (@Tropic.checked q8 q45 _ 51 rfl rfl) q263 :) :); have q266 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q45 5 q21 51 rfl rfl) q265 :); have q270 := (fun (q82 : ¬Tropic.Cmp q8 q58 q33 q34) =>
                 have q267 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q45 0 q34 51 rfl rfl) q82 :); have q268 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) q266 (Tropic.Pack.spot
                 (Nat.pow 51 0)) q267 :); (Tropic.Lin.finish q8 q45 false q33 true (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.spot_intro q8 q45 3 q33 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.spot
                 (Nat.pow 51 0)))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q268) 0 (@Tropic.checked q8 q45 _ 51 rfl rfl) q230 :) :); have q271 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q270) q230 :);
                 have q274 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q272 _ q273) _ (@Tropic.Mag.plus q8 q45 _ _ (@Tropic.Mag.weak q8 q45 _ q58 q35 _ (Tropic.spot_intro q8 q45 2 q35 51 rfl rfl) q33 _
                 (Tropic.spot_intro q8 q45 3 q33 51 rfl rfl) (Tropic.Step.cost_ub _ _ q227) q163 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q45 _ q58 q33 _ (Tropic.spot_intro q8 q45 3 q33 51 rfl rfl) q34 _
                 (Tropic.spot_intro q8 q45 0 q34 51 rfl rfl) (Classical.byContradiction q270) q230 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q276 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q34 51 rfl rfl) _ _
                 (Tropic.spot_intro q8 q45 1 q9 51 rfl rfl) q81 q271 _ q274 q275 :); (Tropic.Mag.finish _ _ q276 :)
               exact Classical.byContradiction q277)
  unfold Z at *
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Q 1000
   let q3 := q2⁻¹
   let q4 := Vane d spare plus
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.zero q6
   let q9 := Scale.R.val (Scale.res G q3)
   have q12 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (Ray.tr q4)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q13 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q14 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q12 q13
   have q15 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q9 (Scale.R.val (Ray.tr q4))) (Tropic.X.NF.atom q6 q9) (Tropic.X.NF.atom q6 (Scale.R.val (Ray.tr q4))) q14
   have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q18 := instHFiniteHFin N
   let q20 := Tropic.Step.one q6
   let q21 : (Tropic.Basis q6) := { base := 3, env := fun h => q20 }
   let q23 := Q 510000000
   have q25 := fun (q22 : Tropic.Good q6 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q6 true true q23) (Tropic.Op.ltNot q6 q7 q23) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q23 true q22)
   have q26 := Tropic.Step.cmp_link q6 (Scale.v G) q23 q20 (@tall _ qi1) q25
   have q28 := fun (q19 : ¬Scale.Mod G 1) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 0 q20 3 rfl rfl) _ _ (Tropic.spot_intro q6 q21 0 q20 3 rfl rfl) q19 q26 _ (Tropic.Mag.zero q6 q21 (Scale.v G))
     (@Tropic.checked q6 q21 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :)
   have q29 := Classical.byContradiction q28
   have q30 := Tropic.Op.subRow q6 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q9) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29)))
   have q31 := Tropic.Op.scaleMul q6 2 q9 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q9) 1 2 rfl (Tropic.Op.castRow q6 2)
   have q32 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q33 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q32 (@Eq.refl Bool true)
   have q34 := Tropic.X.NF.scale q6 q9 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6)))) 0 2 1 0 (@Eq.refl Bool true) q31 (Tropic.X.NF.atom q6 q9) q33
   have q35 := Tropic.X.NF.atom q6 (Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29)))
   have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q37 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q38 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q36 q37
   have q39 := @Iff.mp (Scale.R.val (2 * Scale.res G q3) ≤ Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29))) (@Tropic.Good q6 true true (@Tropic.Op.sub q6 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q9) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29))))) (@Tropic.Op.leSub q6 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) k)
   have q40 := Tropic.X.D.good _ _ q3 _ _ _ (Tropic.X.NF.sub _ _ _ _ _ _ _ q30 q34 q35 q38) q39
   have q41 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q43 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q42 q36 q41
   have q44 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))))
   have q46 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q44 q45
   have q47 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (Ray.tr q4)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29))) (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q48 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q46 q47
   let q51 := Tropic.Step.two q6
   have q52 := _root_.OAI.NumberTheory.RankCircuits.NSA.Scale.mod_one G
   let q53 := Scale.R.val (Ray.pair q4 (const E 1 q52))
   let q54 := Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q52)) - q53
   have q55 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 510000000 rfl
   let q56 := Q 505000000
   have q57 := @Iff.mp _ (¬Tropic.Cmp q6 q56 q23 q20) (@Iff.refl _) (Q_gap q55)
   have q58 := Tropic.Step.cmp_link q6 (Scale.v G) q23 q20 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q57)
   have q63 := fun (q59 : Tropic.Good q6 false false q2) => have q60 := (Iff.mpr (Tropic.Step.inv_good q6 q2 q3 rfl false false) q59 :); have q61 := (Iff.mp (Tropic.Step.inv_good q6 q2 q3 rfl true true)
     (Tropic.Step.of_zero q6 q3 true q60) :); (@Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q7 q2) (@And.left _ _ (@Q_large _)) q61 :)
   let q64 := Scale.R.val (Scale.res G q56)
   let q65 := Tropic.Step.cost q6 q64
   let q66 := q3 - q9
   let q67 := q56 - q64
   have q68 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q20) (Tropic.fork q6 1 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3 (fun h => q54)
                                         (Tropic.fork q6 4 (fun h => q3) fun h => q56))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q65) (Tropic.fork q6 7 (fun h => q64) fun h => q23)) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q56)
     (Tropic.fork q6 10 (fun h => q66) fun h => q67))) }) 1 q2 11 rfl rfl
   have q69 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q20) (Tropic.fork q6 1 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3 (fun h => q54)
                                         (Tropic.fork q6 4 (fun h => q3) fun h => q56))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q65) (Tropic.fork q6 7 (fun h => q64) fun h => q23)) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q56)
     (Tropic.fork q6 10 (fun h => q66) fun h => q67))) }) 2 (Tropic.Step.cost q6 q2) 11 rfl rfl
   have q70 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q51 q64) q2)
   have q71 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q70)
   have q72 := Tropic.Mag.weak _ _ _ q51 _ _ q68 _ _ q69 (Tropic.Step.cost_lb q6 q2) q63 q71
   have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q2 _ (@Tropic.spot_intro q6 _ 2 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q2 (@Tropic.Mag.rootMark q6 _))) _ q72
   have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q20 11 rfl rfl))) _ q73
   have q75 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q20) (Tropic.fork q6 1 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3 (fun h => q54)
                                         (Tropic.fork q6 4 (fun h => q3) fun h => q56))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q65) (Tropic.fork q6 7 (fun h => q64) fun h => q23)) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q56)
     (Tropic.fork q6 10 (fun h => q66) fun h => q67))) }) 0 q20 11 rfl rfl
   have q76 := @Iff.mp _ (¬Tropic.Cmp q6 q51 q2 q20) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q77 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q20) (Tropic.fork q6 1 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3 (fun h => q54) (Tropic.fork q6 4
                                      (fun h => q3) fun h => q56))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q65) (Tropic.fork q6 7 (fun h => q64) fun h => q23)) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q56) (Tropic.fork q6 10
     (fun h => q66) fun h => q67))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
   have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ q68 q76 q58 _ q74 q77
   have q81 := fun (q79 : Tropic.Cmp q6 q64 q20 q54) => Iff.mp (@Iff.refl _) x (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q79)
   have q85 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q20) (Tropic.fork q6 1 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3 (fun h => q54)
                                         (Tropic.fork q6 4 (fun h => q3) fun h => q56))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q65) (Tropic.fork q6 7 (fun h => q64) fun h => q23)) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q56)
     (Tropic.fork q6 10 (fun h => q66) fun h => q67))) }) 8 q23 11 rfl rfl
   have q86 := @Iff.mp _ (¬Tropic.Cmp q6 q51 q23 q20) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q87 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q51 q2) q56) (Scale.v G))
   have q88 := Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ q75 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.rightMark _ _ _ _ q87)
   have q89 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q20) (Tropic.fork q6 1 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3 (fun h => q54) (Tropic.fork q6 4
                                      (fun h => q3) fun h => q56))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q65) (Tropic.fork q6 7 (fun h => q64) fun h => q23)) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q56) (Tropic.fork q6 10
     (fun h => q66) fun h => q67))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 8))))) 11 rfl rfl
   have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ q85 q86 q58 _ q88 q89
   have q91 := @Nat.le_of_ble_eq_true (Nat.succ 1000) 505000000 rfl
   have q92 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q56 q20) (@Iff.refl _) (Q_gap q91)
   have q93 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q20) (Tropic.fork q6 1 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3 (fun h => q54)
                                         (Tropic.fork q6 4 (fun h => q3) fun h => q56))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q65) (Tropic.fork q6 7 (fun h => q64) fun h => q23)) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q56)
     (Tropic.fork q6 10 (fun h => q66) fun h => q67))) }) 5 q56 11 rfl rfl
   have q94 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q20) (Tropic.fork q6 1 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3 (fun h => q54)
                                         (Tropic.fork q6 4 (fun h => q3) fun h => q56))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q65) (Tropic.fork q6 7 (fun h => q64) fun h => q23)) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q56)
     (Tropic.fork q6 10 (fun h => q66) fun h => q67))) }) 9 (Tropic.Step.cost q6 q56) 11 rfl rfl
   have q95 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 _ _ q56 (@Tropic.Mag.leftMark q6 _ _ _ q87))
   have q96 := Tropic.Mag.weak _ _ _ q51 _ _ q93 _ _ q94 (Tropic.Step.cost_lb q6 q56) (Tropic.Step.cmp_z _ _ _ _ q92) q95
   have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q56 _ (@Tropic.spot_intro q6 _ 9 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q56 (@Tropic.Mag.leftMark q6 _ _ _ q87))) _ q96
   have q98 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q75)) _ q97
   have q99 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q20) (Tropic.fork q6 1 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3 (fun h => q54) (Tropic.fork q6 4
                                      (fun h => q3) fun h => q56))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q65) (Tropic.fork q6 7 (fun h => q64) fun h => q23)) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q56) (Tropic.fork q6 10
     (fun h => q66) fun h => q67))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
   have q100 := Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ q93 q92 q58 _ q98 q99
   have q101 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q90 q100) (@Tropic.Mag.forceOut q6 _ _ q56 q20 _ q75 q23 _ q85 q57 q58 _ q88 q89)
   have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ q85 q86 q58 _ (@Tropic.Mag.weak q6 _ _ _ q23 _ q85 q20 _ q75 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q57) (@Tropic.Mag.rightMark q6 _ q51 _ (@Tropic.Mag.rootMark q6 _))) q89
   let q104 := Tropic.Mag.join q6 q51 (Scale.v G)
   have q105 := Tropic.Mag.ofUnit _ _ q104 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofInv q6 _ q2 _ q68 q3 _ (@Tropic.spot_intro q6 _ 4 q3 11 rfl rfl) rfl q63))
   have q106 := Tropic.Mag.plus _ _ _ _ q105 _ (@Tropic.Mag.strong q6 _ q104 q51 q20 _ q75 q2 _ q68 q76 q58)
   have q107 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q75)) 2) _ q106
   have q110 := fun (q102 : ¬Tropic.Cmp q6 (Scale.v G) q3 q20) => have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ (@Tropic.spot_intro q6 _ 4 q3 11 rfl rfl) q102 q58 _ q107 (@Tropic.checked q6 _ _ 11 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q103 q108) :)
   have q111 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q110)
   have q112 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q20 q66) (@Iff.refl _) q111
   have q115 := fun (q113 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q7 q2) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q2 q3 rfl true true)
     (@Tropic.Step.of_zero q6 q3 _ q113))
   have q117 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q51 q2) q56) (Scale.v G)) _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q75))
   have q118 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q51 q2) q56) (Scale.v G)) _ (@Tropic.Mag.ofInv q6 _ q2 _ q68 q3 _ (@Tropic.spot_intro q6 _ 4 q3 11 rfl rfl) rfl q63)
   have q119 := Tropic.Mag.marked _ _ _ _ _ q69 (@Tropic.Mag.rightMark q6 _ q51 q2 (@Tropic.Mag.leftMark q6 _ _ q56 (@Tropic.Mag.leftMark q6 _ _ _ q87)))
   have q124 := fun (q84 : Tropic.Promo q6 true q3 q66) => have q116 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q84) q115 :); have q120 := (Tropic.Mag.plus _ _ _ _ q119 _ (@Tropic.Mag.plus q6 _ _ _
     (@Tropic.Mag.weak q6 _ _ q51 q2 _ q68 _ _ q69 (Tropic.Step.cost_lb q6 q2) q63 q95) _ (@Tropic.Mag.weak q6 _ _ q51 q3 _ (@Tropic.spot_intro q6 _ 4 q3 11 rfl rfl) q66 _ (@Tropic.spot_intro q6 _ 10 q66 11 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q84) q115 q95)) :); have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q117 _ q118) _ q120 :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 10 q66 11 rfl rfl) _ _ q75 q112 q116 _ q121 (@Tropic.checked q6 _ _ 11 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q122) :)
   have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q126 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q127 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q125 q126
   have q128 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q9) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 q9) q127
   have q129 := Tropic.X.D.lack q6 q3 true q66 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q128 q124
   have q130 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q131 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q130 q125 q41
   have q133 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q134 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q135 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q125 q134
   have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := fun (q83 : ¬Tropic.Promo q6 true q3 q9) => have q132 := (Tropic.X.D.lack q6 q3 true q9 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q9) q83 :); have q136 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q132 q133) (Tropic.X.D.negate _ _ _ _ _ q129 q131) q135 :);
     have q138 := (Tropic.X.D.doneNeg _ _ _ _ _ q136 (Tropic.X.NF.atom q6 q3) q137 :); have q139 := (Iff.mp (Tropic.Step.inv_good q6 q2 q3 rfl true true) q138 :);
     (@Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q7 q2) (@And.left _ _ (@Q_large _)) q139 :)
   let q142 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))))
   have q143 := Tropic.Op.subRow q6 (Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29))) q53
   have q144 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q145 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus
     (const E 1 q29))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q146 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q144 q145
   have q147 := Tropic.X.NF.sub _ _ _ _ _ _ _ q143 q35 (Tropic.X.NF.atom q6 q53) q146
   have q149 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q150 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q144 q149 q41
   have q151 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q53) (@Iff.mp _ _ (@RTrop.eq G _ _) eq))
   have q152 := Tropic.Op.subRow q6 (Scale.R.val (Ray.tr q4)) q53
   have q153 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (Ray.tr q4)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))))
   have q154 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q144 q153
   have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ q152 (Tropic.X.NF.atom q6 (Scale.R.val (Ray.tr q4))) (Tropic.X.NF.atom q6 q53) q154
   have q156 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q157 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus
     (const E 1 q29))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q158 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q156 q157
   have q159 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (Ray.tr q4)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29))) (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q160 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q158 q159
   have q163 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q164 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q149 q163
   have q165 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q166 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q12 q164 q165
   have q170 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q141)
   have q172 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 q51 q64) q2) _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q75))
   have q173 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 q51 q64) q2) _ (@Tropic.Mag.ofInv q6 _ q2 _ q68 q3 _ (@Tropic.spot_intro q6 _ 4 q3 11 rfl rfl) rfl q63)
   have q179 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q51 q56) (Scale.v G))
   have q180 := Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ q75 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.rightMark _ _ _ _ q179)
   have q181 := Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ q85 q86 q58 _ q180 q89
   have q182 := Tropic.Mag.joinOut _ _ _ _ q181 (@Tropic.Mag.forceOut q6 _ _ q56 q20 _ q75 q23 _ q85 q57 q58 _ q180 q89)
   have q185 := fun (q183 : Tropic.Good q6 false false q65) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q183)
   have q188 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q56 _ q94 (@Tropic.Mag.rightMark q6 _ q51 q56 (@Tropic.Mag.leftMark q6 _ _ _ q179))) _ (@Tropic.Mag.weak q6 _ _ q51 q56 _ q93 _ _ q94 (Tropic.Step.cost_lb q6 q56)
     (Tropic.Step.cmp_z _ _ _ _ q92) (@Tropic.Mag.leftMark q6 _ q51 q56 (@Tropic.Mag.leftMark q6 _ _ _ q179)))
   have q197 := @Iff.mp _ (¬Tropic.Cmp q6 q51 q56 q20) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q198 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q20) (Tropic.fork q6 1 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3 (fun h => q54) (Tropic.fork q6 4
                                       (fun h => q3) fun h => q56))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q65) (Tropic.fork q6 7 (fun h => q64) fun h => q23)) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q56) (Tropic.fork q6 10
     (fun h => q66) fun h => q67))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
   let q201 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q64 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q203 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q201 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q204 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q201) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q56
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q205 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q201 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q206 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q207 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q205 q206
   have q208 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q56 q64) (Tropic.X.NF.atom q6 q56) (Tropic.X.NF.atom q6 q64) q207
   have q209 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q210 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q205 q209 q41
   have q212 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q213 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q205 q212
   have q215 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q224 := fun (q177 : Tropic.Cmp q6 q51 q65 q20) => have q186 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 6 q65 11 rfl rfl) _ _ q75 q177 q185 (@Tropic.Mag.leftMark q6 _ q51 q56 (@Tropic.Mag.leftMark q6 _ _ _ q179)) :);
     have q187 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.scaleLB q6 _ _ q64 _ (@Tropic.spot_intro q6 _ 6 q65 11 rfl rfl)) _ q186 :); have q191 := (fun (q178 : ¬Tropic.Cmp q6 (Scale.v G) q56 q20) =>
     have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ q93 q178 q58 _ (Tropic.Mag.plus _ _ _ _ q187 _ q188) (@Tropic.checked q6 _ _ 11 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q182 q189) :) :);
     have q192 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q56) (Classical.byContradiction q191) :); have q193 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q20 q67) (@Iff.refl _) q192 :); have q200 := (fun
     (q195 : Tropic.Promo q6 true q56 q64) => have q196 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q51 q51 q64 _ (@Tropic.spot_intro q6 _ 7 q64 11 rfl rfl) q65 _ (@Tropic.spot_intro q6 _ 6 q65 11 rfl rfl)
     (Tropic.Step.cost_lb q6 q64) (@Tropic.Step.cmp_link q6 q51 q56 q64 (@Tropic.Step.promo_cmp q6 q56 q64 _ q195) (Tropic.Step.cmp_z _ _ _ _ q92)) (@Tropic.Mag.rootMark q6 q51)) _ (@Tropic.Mag.plus q6 _ q51 _
     (@Tropic.Mag.weak q6 _ q51 q51 q65 _ (@Tropic.spot_intro q6 _ 6 q65 11 rfl rfl) q20 _ q75 q177 q185 (@Tropic.Mag.rootMark q6 q51)) _ (@Tropic.Mag.weak q6 _ q51 q51 q56 _ q93 q64 _ (@Tropic.spot_intro q6 _ 7 q64 11 rfl rfl)
     (@Tropic.Step.promo_cmp q6 q56 q64 _ q195) (Tropic.Step.cmp_z _ _ _ _ q92) (@Tropic.Mag.rootMark q6 q51))) :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ q93 q197 q58 _ q196 q198 :); (Tropic.Mag.finish _ _ q199 :) :);
     have q202 := (Tropic.X.D.lack q6 q56 true q64 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q201) (Tropic.X.NF.atom q6 q64) q200 :); have q218 := (fun (q194 : ¬Tropic.Promo q6 true q56 q67) =>
     have q211 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q6 q56 true q67 q204 q208 q194) q210 :); have q214 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q202 q203) q211 q213 :);
     have q216 := (Tropic.X.D.doneNeg _ _ _ _ _ q214 (Tropic.X.NF.atom q6 q56) q215 :); (@Iff.mp (0 < q56) (¬Tropic.Good q6 true true q56) (Tropic.Op.ltNot q6 q7 q56) (@And.left _ _ (@Q_large _)) q216 :) :);
     have q219 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q218) :); have q220 := (Tropic.Step.cmp_link _ q51 _ _ q219 (Tropic.Step.cmp_z _ _ _ _ q92) :); have q221 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.strong q6 _ q104 q2 q20 _ q75 q56 _ q93 q92 q58) _ (@Tropic.Mag.weak q6 _ q104 q51 q56 _ q93 q67 _ (@Tropic.spot_intro q6 _ 11 q67 11 rfl rfl) q219 (Tropic.Step.cmp_z _ _ _ _ q92) (@Tropic.Mag.leftMark q6 q104 q51 _
     (@Tropic.Mag.rootMark q6 q104))) :); have q222 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 11 q67 11 rfl rfl) _ _ q75 q193 q220 _ q221 (@Tropic.checked q6 _ _ 11 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q103 q222) :)
   have q225 := Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.cost_ub _ _ q224) q185
   have q226 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q20) (Tropic.fork q6 1 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3 (fun h => q54)
                                          (Tropic.fork q6 4 (fun h => q3) fun h => q56))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q65) (Tropic.fork q6 7 (fun h => q64) fun h => q23)) (Tropic.fork q6 9 (fun h =>
     Tropic.Step.cost q6 q56) (Tropic.fork q6 10 (fun h => q66) fun h => q67))) }) 7 q64 11 rfl rfl
   have q227 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q20) (Tropic.fork q6 1 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3 (fun h => q54)
                                          (Tropic.fork q6 4 (fun h => q3) fun h => q56))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q65) (Tropic.fork q6 7 (fun h => q64) fun h => q23)) (Tropic.fork q6 9 (fun h =>
     Tropic.Step.cost q6 q56) (Tropic.fork q6 10 (fun h => q66) fun h => q67))) }) 6 q65 11 rfl rfl
   have q228 := Tropic.Mag.weak _ _ _ q51 _ _ q226 _ _ q227 (Tropic.Step.cost_lb q6 q64) q225 q71
   have q234 := fun (q231 : ¬Tropic.Cmp q6 (Scale.v G) q56 q20) => have q232 := (Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ q93 q231 q58 _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q75)) _ q188) q99 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q182 q232) :)
   have q235 := Tropic.Op.impApp _ _ (@Scale.res_approx G q56) (Classical.byContradiction q234)
   have q236 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q20 q67) (@Iff.refl _) q235
   have q241 := fun (q230 : Tropic.Promo q6 true q56 q67) => have q237 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q230) (Tropic.Step.cmp_z _ _ _ _ q92) :); have q238 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.strong q6 _ q104 q2 q20 _ q75 q56 _ q93 q92 q58) _ (@Tropic.Mag.weak q6 _ q104 q51 q56 _ q93 q67 _ (@Tropic.spot_intro q6 _ 11 q67 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q230) (Tropic.Step.cmp_z _ _ _ _ q92)
     (@Tropic.Mag.leftMark q6 q104 q51 _ (@Tropic.Mag.rootMark q6 q104))) :); have q239 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 11 q67 11 rfl rfl) _ _ q75 q236 q237 _ q238 (@Tropic.checked q6 _ _ 11 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q103 q239) :)
   have q242 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q208 q241) q210
   have q246 := fun (q229 : ¬Tropic.Promo q6 true q56 q64) => have q243 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q6 _ q56 _ _ (@Tropic.X.D.lack q6 q56 _ q64 _ (Tropic.X.NF.atom q6 q64) q229) q203) q242 q213 :);
     have q244 := (Tropic.X.D.doneNeg _ _ _ _ _ q243 (Tropic.X.NF.atom q6 q56) q215 :); (@Iff.mp (0 < q56) (¬Tropic.Good q6 true true q56) (Tropic.Op.ltNot q6 q7 q56) (@And.left _ _ (@Q_large _)) q244 :)
   have q247 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q246)
   have q248 := Tropic.Mag.weak _ _ _ q51 _ _ q93 _ _ q226 q247 (Tropic.Step.cmp_z _ _ _ _ q92) q71
   have q249 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q75)) _ (@Tropic.Mag.marked q6 _ _ q64 _ (@Tropic.spot_intro q6 _ 6 q65 11 rfl rfl)
     (@Tropic.Mag.rightMark q6 _ q51 q64 (Tropic.Mag.leftMark _ _ _ _ q70)))) _ (Tropic.Mag.plus _ _ _ _ q228 _ q248)
   have q250 := Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ q93 q92 q58 _ q249 (@Tropic.checked q6 _ _ 11 rfl (@Eq.refl Bool true))
   have q254 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (Ray.tr q4)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q255 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q256 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val
     (Ray.tr q4)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q257 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q254 q255 q256
   have q258 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q155 q151) (Tropic.X.D.negate _ _ _ _ _ q129 q131) q257
   have q259 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus
     (const E 1 q29))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))))
   have q260 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29)))
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q261 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q156 q259 q260
   have q262 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val
     (Ray.tr q4)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (ravg fun i => tap d (ipair spare i) plus (const E 1 q29))) (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q263 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q261 q262
   have q265 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q266 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q12 q265
   have q267 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q125 q149 q41
   have q268 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q266 q267 q134
   have q272 := fun (q1 : ¬Scale.res G q3 ≤ Ray.tr q4) => have q11 := (fun (q8 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 (Scale.R.val (Ray.tr q4)))) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q9 _)
     (@Tropic.Step.sign_cover q6 _ q8))) :); have q16 := (Tropic.X.D.good _ _ q3 _ _ _ q15 (Classical.byContradiction q11) :); have q49 := (Tropic.X.D.plus _ _ _ _ _ _ q16 (Tropic.X.D.negate _ _ _ _ _ q40 q43) q48 :);
     have q162 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.good q6 _ q9 _ _ _ q15 (Classical.byContradiction q11)) (@Tropic.X.D.negate q6 _ q9 _ _ (@Tropic.X.D.good q6 _ q9 _ _ _
     (Tropic.X.NF.sub _ _ _ _ _ _ _ q30 q34 q35 q38) q39) q43) q48 :); have q169 := (fun (q82 : ¬Tropic.Cmp q6 q51 q9 q54) => have q148 := (Tropic.X.D.small q6 true q9 true q54 q142 q147 q82 :); have q161 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q148 q150) (Tropic.X.D.good _ _ q9 _ _ _ q155 q151) q160 :); have q167 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q162 q161 q166) (Tropic.X.NF.atom q6 q9) q125 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q141) q167 :) :); have q171 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q169) (Tropic.Step.cmp_link _ q51 _ _ q170 q115) :); have q252 := (fun
     (q50 : Tropic.Cmp q6 q51 q3 q54) => have q174 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q2 _ q69 (@Tropic.Mag.rightMark q6 _ _ q2 q70)) _ (@Tropic.Mag.plus q6 _ _ _ q72 _ (@Tropic.Mag.weak q6 _ _ q51 q3 _
     (@Tropic.spot_intro q6 _ 4 q3 11 rfl rfl) q54 _ (@Tropic.spot_intro q6 _ 3 q54 11 rfl rfl) q50 q115 q71)) :); have q175 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q172 _ q173) _ q174 :);
     have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 q54 11 rfl rfl) _ _ q75 q81 q171 _ q175 (@Tropic.checked q6 _ _ 11 rfl (@Eq.refl Bool true)) :); have q251 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q78 q176) q250 :); (Tropic.Mag.finish _ _ q251 :) :); have q253 := (Tropic.X.D.small q6 true q3 true q54 q142 q147 q252 :); have q264 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q253 q150) q258 q263 :); have q269 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q49 q264 q268) (Tropic.X.NF.atom q6 q3) q137 :); have q270 := (Iff.mp
     (Tropic.Step.inv_good q6 q2 q3 rfl true true) q269 :); (@Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q7 q2) (@And.left _ _ (@Q_large _)) q270 :)
   exact Classical.byContradiction q272)

set_option maxHeartbeats 4000000 in
theorem First.upper (h : d.First) (p : d.Plays)
    {Z} (cal : d.bay.Cal Z) (z : Pale Z) :
    (d.Vane spare plus).pair Z ≤ₐ[wGoal G] G.res' (warm^2) (by (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1
                                                                have q2 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 510000000 rfl
                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                let q5 := Q 501000000
                                                                have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                                                have q7 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) (Tropic.Step.one q4) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                have q8 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h =>
                                                                  warm ^ 2) (Tropic.fork q4 3 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 0 (Tropic.Step.one q4) 13 rfl rfl
                                                                have q9 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h =>
                                                                  warm ^ 2) (Tropic.fork q4 3 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 1 (Q 510000000) 13 rfl rfl
                                                                have q10 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.rightMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))
                                                                have q11 := Tropic.checked q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h =>
                                                                  warm ^ 2) (Tropic.fork q4 3 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
                                                                have q12 := Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q9 q6 q7 _ q10 q11
                                                                have q15 := fun (q13 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                  (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q13)
                                                                have q16 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h =>
                                                                  warm ^ 2) (Tropic.fork q4 3 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 3 q5 13 rfl rfl
                                                                have q17 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h =>
                                                                  warm ^ 2) (Tropic.fork q4 3 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 2 (warm ^ 2 :) 13 rfl rfl
                                                                have q18 := Tropic.Mag.ofPow _ _ _ _ q16 _ _ q17 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (warm ^ 2 :)) q15
                                                                have q19 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 q5 (Scale.v G)) _ q18
                                                                have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q8)) _ q19
                                                                have q21 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h =>
                                                                  warm ^ 2) (Tropic.fork q4 3 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 4 (Tropic.Step.cost q4 q5) 13 rfl rfl
                                                                have q22 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q5 (Scale.v G))
                                                                have q23 := Tropic.Mag.marked _ _ _ _ _ q21 (Tropic.Mag.leftMark _ _ _ _ q22)
                                                                have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q23 2) _ (@Tropic.Mag.times q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ q5 _ q16 _ _ q21 (@Tropic.Step.cost_lb q4 q5) q15
                                                                  (@Tropic.Mag.twoMark q4 _)) 2)
                                                                have q27 := fun (q1 : (¬Scale.Mod G (warm ^ 2) :)) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) q1 q7 _
                                                                  (Tropic.Mag.plus _ _ _ _ q20 _ q24) (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q12 q25) :)
                                                                exact Classical.byContradiction q27)) * Z.tr := by
  have k : ravg (fun i => d.tap (ipair spare i) plus Z) ≤ₐ[wGoal G]
      G.res' (warm^2) (by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q2 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 510000000 rfl
                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                           let q5 := Q 501000000
                           have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                           have q7 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) (Tropic.Step.one q4) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6)
                           have q8 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2) (Tropic.fork q4 3 (fun h => q5)
                             fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 0 (Tropic.Step.one q4) 13 rfl rfl
                           have q9 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2) (Tropic.fork q4 3 (fun h => q5)
                             fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 1 (Q 510000000) 13 rfl rfl
                           have q10 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.rightMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))
                           have q11 := Tropic.checked q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2) (Tropic.fork q4 3 (fun h => q5)
                             fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
                           have q12 := Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q9 q6 q7 _ q10 q11
                           have q15 := fun (q13 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                             (Tropic.Step.of_zero q4 q5 true q13)
                           have q16 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2) (Tropic.fork q4 3 (fun h => q5)
                             fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 3 q5 13 rfl rfl
                           have q17 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2) (Tropic.fork q4 3 (fun h => q5)
                             fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 2 (warm ^ 2 :) 13 rfl rfl
                           have q18 := Tropic.Mag.ofPow _ _ _ _ q16 _ _ q17 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (warm ^ 2 :)) q15
                           have q19 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 q5 (Scale.v G)) _ q18
                           have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q8)) _ q19
                           have q21 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2) (Tropic.fork q4 3 (fun h => q5)
                             fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 4 (Tropic.Step.cost q4 q5) 13 rfl rfl
                           have q22 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q5 (Scale.v G))
                           have q23 := Tropic.Mag.marked _ _ _ _ _ q21 (Tropic.Mag.leftMark _ _ _ _ q22)
                           have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q23 2) _ (@Tropic.Mag.times q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ q5 _ q16 _ _ q21 (@Tropic.Step.cost_lb q4 q5) q15 (@Tropic.Mag.twoMark q4 _)) 2)
                           have q27 := fun (q1 : (¬Scale.Mod G (warm ^ 2) :)) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) q1 q7 _ (Tropic.Mag.plus _ _ _ _ q20 _ q24)
                             (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q12 q25) :)
                           exact Classical.byContradiction q27)) * Z.tr := by
    (suffices q0 : ∀ (i : NSA.Obj.El Bank), AlmostLE (wGoal G) (tap d (ipair spare i) plus Z) (Scale.res' G (warm ^ 2) (Classical.byContradiction fun h => (fun h h_1 h_2 h_3 h_4 h_5 h_6 =>
       Tropic.Mag.finish { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Tropic.Mag.joinOut { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Q 501000000) (Scale.v G)
       (Tropic.Mag.forceOut { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                     (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                     fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Q 501000000) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } 0
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 13 (Eq.refl
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 13)) (Q 510000000) (Tropic.Pack.spot (Nat.pow 13 1))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } 1 (Q 510000000) 13 (Eq.refl (Q 510000000)) (Eq.refl 13)) h h_1 (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
       (Tropic.Mag.weak { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                 (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                 fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Scale.v G) (Q 510000000) (Tropic.Pack.spot (Nat.pow 13 1))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } 1 (Q 510000000) 13 (Eq.refl (Q 510000000)) (Eq.refl 13))
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } 0
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 13 (Eq.refl
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 13)) h_2 h_3
       (Tropic.Mag.rightMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Q 501000000) (Scale.v G)
       (Tropic.Mag.rootMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G))))) (Tropic.checked { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 (Eq.refl 13) (Eq.refl true)))
       (Tropic.Mag.forceOut { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                     (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                     fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Scale.v G) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } 0
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 13 (Eq.refl
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 13)) (warm ^ 2) (Tropic.Pack.spot (Nat.pow 13 2))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } 2 (warm ^ 2) 13 (Eq.refl (warm ^ 2)) (Eq.refl 13)) h_4 h_1 (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) 2)))
       (Tropic.Mag.plus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                 (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                 fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
       (Tropic.Mag.plus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                 (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                 fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.Mag.ofUnit { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.Mag.ofOne { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                  (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                  (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                  fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } 0
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 13 (Eq.refl
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 13)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 2)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))
       (Tropic.Mag.ofUnit { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))
       (Tropic.Mag.ofPow { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                  (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                  (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                  fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Q 501000000) (Tropic.Pack.spot (Nat.pow 13 3))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } 3 (Q 501000000) 13 (Eq.refl (Q 501000000)) (Eq.refl 13)) (warm ^ 2)
       (Tropic.Pack.spot (Nat.pow 13 2))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } 2 (warm ^ 2) 13 (Eq.refl (warm ^ 2)) (Eq.refl 13)) 2 (Eq.refl (warm ^ 2)) h_5)))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) 2))
       (Tropic.Mag.plus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                 (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                 fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) 2)
       (Tropic.Mag.times { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                  (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                  (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                  fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
       (Tropic.Mag.marked { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Q 501000000) (Tropic.Pack.spot (Nat.pow 13 4))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } 4
       (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)) 13 (Eq.refl
       (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) (Eq.refl 13))
       (Tropic.Mag.leftMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Q 501000000) (Scale.v G)
       (Tropic.Mag.rootMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) 2)
       (Tropic.Mag.times { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                  (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                  (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                  fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))
       (Tropic.Mag.weak { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                 (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                 fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)) (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Q 501000000) (Tropic.Pack.spot (Nat.pow 13 3))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } 3 (Q 501000000) 13 (Eq.refl (Q 501000000)) (Eq.refl 13))
       (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)) (Tropic.Pack.spot (Nat.pow 13 4))
       (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1
                                                                                                                                                   (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0
                                                                                                                                                   (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                                                                                                                                   fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } 4
       (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)) 13 (Eq.refl
       (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) (Eq.refl 13)) h_6 h_5
       (Tropic.Mag.twoMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000)
       (Scale.v G)))) 2))) (Tropic.checked { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 13, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) fun h => Q 510000000) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
       (fun h => warm ^ 2) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (fun h => Q 501000000) fun h =>
       Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) } (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 3)))) 2)))) 13 (Eq.refl 13) (Eq.refl true))))) ((Iff.refl ¬Grow (Q 501000000) (Q 510000000) 1).mp (Q_gap (Nat.le_of_ble_eq_true (Eq.refl true))))
       (Tropic.Step.cmp_link { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v G) (Q 510000000)
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) tall
       (Tropic.Step.cmp_z { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000) (Q 510000000)
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) ((Iff.refl ¬Grow (Q 501000000) (Q 510000000) 1).mp (Q_gap (Nat.le_of_ble_eq_true
       (Eq.refl true)))))) tall (Tropic.Step.cmp_z { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000) (Q 510000000)
       (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) ((Iff.refl ¬Grow (Q 501000000) (Q 510000000) 1).mp (Q_gap (Nat.le_of_ble_eq_true
       (Eq.refl true))))) h ((fun h h_1 => h (Tropic.Step.of_zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000) true h_1))
       ((Tropic.Op.ltNot { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
       (Q 501000000)).mp (Q_large 501000000).left)) (Tropic.Step.cost_lb { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 501000000))) * Ray.tr Z) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q6 := instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
        have q12 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Bank) (q3 : Plot q2) => have q5 := (fun (q4 : NSA.Obj.El q1.obj) => @ipair._proof_1 Bit Bank spare (q2 q4) :); have q7 := (@legal_auto _ _ _ q6 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) spare) q1 :); have q8 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q5 (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q7 q3) :); have q9 := (@Plot.app _ _ _ _ _ _ _ _
          (@legal_tap _ qi1 κ C E d q1) (fun i => ipair spare (q2 i)) q8 :); have q10 := (Plot.app q9 (@legal_auto _ _ _ (instAllLegalEl Bit) plus q1) :); have q11 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q1 :);
          (Plot.app q10 q11 :)
        have q13 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => tap d
          (ipair spare i) plus Z) q12
        have q14 := instHFiniteHFin N
        have q15 := @Scale.Small.testable _ _ (@instSmallBankOfDeep _ qi1)
        have q16 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Bank)) q15
        have q17 := @instModMassMeasure Bank G (HDist.unif Bank)
        have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) ravg (instSummatorRElReval (HDist.measure (HDist.unif Bank))) (fun i => tap d (ipair spare i) plus Z) q13
        have q19 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (wGoal G) 1
        have q20 := @instSupportSupp Bank (HDist.measure (HDist.unif Bank))
        have q21 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ q20
        have q22 := @Scale.instIsStrictOrderedRingR G
        have q23 := @instDisplayRElRexpectOfNat _ G _ q16
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (wGoal G)) _ _ _ _ q18 (@Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q16) _ rfl) q19 q0)); intro i
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q3 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 510000000 rfl
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Q 501000000
     have q7 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) (Tropic.Step.one q5)) (@Iff.refl _) (Q_gap q3)
     have q8 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) (Tropic.Step.one q5) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
     have q9 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => warm ^ 2) (Tropic.fork q5 3 (fun h => q6) fun h =>
       Tropic.Step.cost q5 q6)) } : (Tropic.Basis q5)) :) 0 (Tropic.Step.one q5) 13 rfl rfl
     have q10 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => warm ^ 2) (Tropic.fork q5 3 (fun h => q6) fun h =>
       Tropic.Step.cost q5 q6)) } : (Tropic.Basis q5)) :) 1 (Q 510000000) 13 rfl rfl
     have q11 := Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q9 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q5 _ q6 _ (@Tropic.Mag.rootMark q5 _))
     have q12 := Tropic.checked q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => warm ^ 2) (Tropic.fork q5 3 (fun h => q6) fun h =>
       Tropic.Step.cost q5 q6)) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
     have q13 := Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q10 q7 q8 _ q11 q12
     have q16 := fun (q14 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q14)
     have q17 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => warm ^ 2) (Tropic.fork q5 3 (fun h => q6) fun h =>
       Tropic.Step.cost q5 q6)) } : (Tropic.Basis q5)) :) 3 q6 13 rfl rfl
     have q18 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => warm ^ 2) (Tropic.fork q5 3 (fun h => q6) fun h =>
       Tropic.Step.cost q5 q6)) } : (Tropic.Basis q5)) :) 2 (warm ^ 2 :) 13 rfl rfl
     have q19 := Tropic.Mag.ofPow _ _ _ _ q17 _ _ q18 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (warm ^ 2 :)) q16
     have q20 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q6 (Scale.v G)) _ q19
     have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q9)) _ q20
     have q22 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => warm ^ 2) (Tropic.fork q5 3 (fun h => q6) fun h =>
       Tropic.Step.cost q5 q6)) } : (Tropic.Basis q5)) :) 4 (Tropic.Step.cost q5 q6) 13 rfl rfl
     have q23 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q6 (Scale.v G))
     have q24 := Tropic.Mag.marked _ _ _ _ _ q22 (Tropic.Mag.leftMark _ _ _ _ q23)
     have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q24 2) _ (@Tropic.Mag.times q5 _ _ _ (@Tropic.Mag.weak q5 _ _ _ q6 _ q17 _ _ q22 (@Tropic.Step.cost_lb q5 q6) q16 (@Tropic.Mag.twoMark q5 _)) 2)
     have q28 := fun (q2 : (¬Scale.Mod G (warm ^ 2) :)) => have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q5 _ 2 _ 13 rfl rfl) q2 q8 _ (Tropic.Mag.plus _ _ _ _ q21 _ q25) (@Tropic.checked q5 _ _ 13 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q26) :)
     have q29 := Classical.byContradiction q28
     let q30 := Scale.res' G (warm ^ 2) q29 * Ray.tr Z
     have q32 := @Scale.instIsStrictOrderedRingR G
     let q33 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q32 }
     let q34 := Tropic.Step.two q33
     let q35 := tap d (ipair spare i) plus Z - q30
     let q36 := max q35 0
     let q37 := Tropic.Op.sub q33 q36 (Tropic.Step.zero q33)
     have q38 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q39 := @tap_le._proof_1 _ qi1
     let q40 : (Tropic.Basis q33) := { base := 29, env := Tropic.fork q33 5 (Tropic.fork q33 2 (Tropic.fork q33 0 (fun h => burn (X d (ipair spare i) plus) warm) (Tropic.fork q33 1 (fun h => Tropic.Step.one q33) fun h => q36))
                                         (Tropic.fork q33 3 (fun h => q37) (Tropic.fork q33 4 (fun h => q35) fun h => q30))) (Tropic.fork q33 8 (Tropic.fork q33 6 (fun h => tap d (ipair spare i) plus Z) (Tropic.fork q33 7 (fun h =>
       Tropic.Op.sub q33 q36 q35) fun h => Tropic.Step.zero q33)) (Tropic.fork q33 9 (fun h => 4 * burn (X d (ipair spare i) plus) warm) (Tropic.fork q33 10 (fun h => Scale.res' G (warm ^ 2) q39 * Ray.tr Z + 4 * burn (X d
       (ipair spare i) plus) warm) fun h => Tropic.Op.sub q33 (tap d (ipair spare i) plus Z) (Scale.res' G (warm ^ 2) q39 * Ray.tr Z + 4 * burn (X d (ipair spare i) plus) warm)))) }
     have q41 := Tropic.spot_intro q33 q40 7 (Tropic.Op.sub q33 q36 q35) 29 rfl rfl
     have q42 := Tropic.Lin.radd _ _ _ _ q41 _ _ (Tropic.spot_intro q33 q40 4 q35 29 rfl rfl) _ _ (Tropic.spot_intro q33 q40 2 q36 29 rfl rfl) (Tropic.Op.subRow q33 q36 q35)
     have q43 := Tropic.spot_intro q33 q40 8 (Tropic.Step.zero q33) 29 rfl rfl
     have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q33 q40 3 q37 29 rfl rfl) _ _ q43 _ _ (Tropic.spot_intro q33 q40 2 q36 29 rfl rfl) (Tropic.Op.subRow q33 q36 (Tropic.Step.zero q33))
     have q45 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzNeg _ _ _ q44)
     have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q33 _ _ (@Tropic.Lin.radd q33 _ q35 _ (@Tropic.spot_intro q33 _ 4 q35 29 rfl rfl) q30 _ (@Tropic.spot_intro q33 _ 5 q30 29 rfl rfl) _ _ (@Tropic.spot_intro q33 _ 6 _ 29 rfl rfl)
       (@Tropic.Op.subRow q33 _ q30))) _ q45
     have q47 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q33 q40 _ _ (@Tropic.spot_intro q33 q40 9 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q33 q40 0 _ 29 rfl rfl) 1 4 (@Tropic.Op.scaleMul q33 _ _ _ 1 4 rfl (@Tropic.Op.castRow q33 4)))
     have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.rzPlus q33 q40 _ (@Tropic.Lin.radd q33 q40 q30 _ (@Tropic.spot_intro q33 q40 5 q30 29 rfl rfl) _ _ (@Tropic.spot_intro q33 q40 9 _ 29 rfl rfl) _ _
       (@Tropic.spot_intro q33 q40 10 _ 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q33 q40 _ _ (@Tropic.spot_intro q33 q40 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q33 q40 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q33 q40 6 _ 29 rfl rfl)
       (@Tropic.Op.subRow q33 _ _)))
     have q49 := Tropic.Lin.ofZero _ _ true q37 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q48)
     have q50 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q33))
     have q51 := Tropic.Lin.plus _ _ _ _ _ q49 (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q43 q50)
     have q56 := @Iff.mp _ (¬Tropic.Cmp q33 (Scale.res G (Q 500000000)) (Tropic.Step.one q33) (burn (X d (ipair spare i) plus) warm)) (@Iff.refl _) (@warm_tail _ qi1 _ _ _ _ h (ipair spare i))
     have q58 := Tropic.Lin.ofGood _ _ false q36 false _ _ q43 rfl
     have q62 := Tropic.checked q33 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
     have q71 := Tropic.spot_intro q33 q40 11 (Tropic.Op.sub q33 (tap d (ipair spare i) plus Z) (Scale.res' G (warm ^ 2) q39 * Ray.tr Z + 4 * burn (X d (ipair spare i) plus) warm) :) 29 rfl rfl
     have q72 := @Iff.mp _ (Tropic.Good q33 true true (Tropic.Op.sub q33 (tap d (ipair spare i) plus Z) (Scale.res' G (warm ^ 2) q39 * Ray.tr Z + 4 * burn (X d (ipair spare i) plus) warm)) :) (@Tropic.Op.leSub q33 _ _)
       (@tap_le _ qi1 _ _ _ d (ipair spare i) _ z)
     have q83 := Tropic.spot_intro q33 q40 1 (Tropic.Step.one q33) 29 rfl rfl
     have q84 := Tropic.Mag.rootMark q33 (Scale.res G (Q 500000000))
     have q87 := Tropic.spot_intro q33 q40 0 (burn (X d (ipair spare i) plus) warm) 29 rfl rfl
     have q88 := Tropic.checked q33 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
     have q90 := fun (q1 : ¬AlmostLE (wGoal G) (tap d (ipair spare i) plus Z) q30) => have q55 := (fun (q54 : ¬Tropic.Cmp q33 (Scale.res G (Q 500000000)) (Tropic.Step.one q33) q36) => q1 (@Iff.mpr _ _ (@Iff.refl _) q54) :);
       have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q56) :); have q64 := (fun (q53 : ¬Tropic.Cmp q33 q34 q36 q37) => have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q33 q40 3 q37 29 rfl rfl) q53 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q58 (Tropic.Pack.spot (Nat.pow 29 3)) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q33 q40 _ q36 _ (Tropic.Lin.rzNeg _ _ _ q44)) _ q60 :); (Tropic.Lin.finish q33 q40 false q36 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q33 q40 2 q36 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot
       (Nat.pow 29 3)))) q61 0 q62 q57 :) :); have q67 := (fun (q52 : ¬Tropic.Good q33 false false (Tropic.Op.sub q33 q36 q35)) => have q65 := (Tropic.Op.maxComp q33 q35 (Tropic.Step.zero q33) q52 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q64) q57 q65 :) :); have q68 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q67) :); have q78 := (fun (q75 : Tropic.Good q33 true true q37) => have q76 := (Tropic.Step.sign_zero _ q37
       (Tropic.Op.maxY q33 q35 (Tropic.Step.zero q33)) q75 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q57 q76 :) :); have q80 := (fun (q31 : ¬Tropic.Cmp q33 q34 q37 (burn (X d (ipair spare i) plus) warm)) =>
       have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q33 q40 0 _ 29 rfl rfl) q31 :); have q70 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q69 4 :);
       have q73 := (Tropic.Lin.plus _ _ _ _ _ q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q71 q72) :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q41 q68) _ q73 :); (Tropic.Lin.finish q33 q40 true q37 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q33 _ 3 q37 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 9)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))))) (Tropic.Pack.spot
       (Nat.pow 29 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) 4) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 11)))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q74) 0 (@Tropic.checked q33 q40 _ 29 rfl rfl) q78 :) :); have q81 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q57 :);
       have q82 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q81 :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ q83 _ _ (Tropic.spot_intro q33 q40 2 q36 29 rfl rfl) (Classical.byContradiction q55)
       (Tropic.Step.cmp_z _ _ _ _ q56) q84 :); have q86 := (Tropic.Mag.plus _ _ _ _ q85 _ (@Tropic.Mag.plus q33 q40 _ _ (@Tropic.Mag.weak q33 q40 _ q34 q36 _ (Tropic.spot_intro q33 q40 2 q36 29 rfl rfl) q37 _
       (Tropic.spot_intro q33 q40 3 q37 29 rfl rfl) (Classical.byContradiction q64) q57 (@Tropic.Mag.twoMark q33 _)) _ (@Tropic.Mag.weak q33 q40 _ q34 q37 _ (Tropic.spot_intro q33 q40 3 q37 29 rfl rfl) _ _
       (@Tropic.spot_intro q33 q40 0 _ 29 rfl rfl) (Classical.byContradiction q80) q81 (@Tropic.Mag.twoMark q33 _))) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ q87 _ _ q83 q56 q82 _ q86 q88 :); (Tropic.Mag.finish _ _ q89 :)
     exact Classical.byContradiction q90)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Ray.pair (Vane d spare plus) Z
   have q4 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 510000000 rfl
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Q 501000000
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 510000000) (Tropic.Step.one q6)) (@Iff.refl _) (Q_gap q4)
   have q9 := Tropic.Step.cmp_link q6 (Scale.v G) (Q 510000000) (Tropic.Step.one q6) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
   have q10 := Tropic.spot_intro q6 (({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => warm ^ 2) (Tropic.fork q6 3 (fun h => q7) fun h =>
     Tropic.Step.cost q6 q7)) } : (Tropic.Basis q6)) :) 0 (Tropic.Step.one q6) 13 rfl rfl
   have q11 := Tropic.spot_intro q6 (({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => warm ^ 2) (Tropic.fork q6 3 (fun h => q7) fun h =>
     Tropic.Step.cost q6 q7)) } : (Tropic.Basis q6)) :) 1 (Q 510000000) 13 rfl rfl
   have q12 := Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q10 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ q7 _ (@Tropic.Mag.rootMark q6 _))
   have q13 := Tropic.checked q6 (({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => warm ^ 2) (Tropic.fork q6 3 (fun h => q7) fun h =>
     Tropic.Step.cost q6 q7)) } : (Tropic.Basis q6)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
   have q14 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q8 q9 _ q12 q13
   have q17 := fun (q15 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q15)
   have q18 := Tropic.spot_intro q6 (({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => warm ^ 2) (Tropic.fork q6 3 (fun h => q7) fun h =>
     Tropic.Step.cost q6 q7)) } : (Tropic.Basis q6)) :) 3 q7 13 rfl rfl
   have q19 := Tropic.spot_intro q6 (({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => warm ^ 2) (Tropic.fork q6 3 (fun h => q7) fun h =>
     Tropic.Step.cost q6 q7)) } : (Tropic.Basis q6)) :) 2 (warm ^ 2 :) 13 rfl rfl
   have q20 := Tropic.Mag.ofPow _ _ _ _ q18 _ _ q19 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (warm ^ 2 :)) q17
   have q21 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 q7 (Scale.v G)) _ q20
   have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q10)) _ q21
   have q23 := Tropic.spot_intro q6 (({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => warm ^ 2) (Tropic.fork q6 3 (fun h => q7) fun h =>
     Tropic.Step.cost q6 q7)) } : (Tropic.Basis q6)) :) 4 (Tropic.Step.cost q6 q7) 13 rfl rfl
   have q24 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q7 (Scale.v G))
   have q25 := Tropic.Mag.marked _ _ _ _ _ q23 (Tropic.Mag.leftMark _ _ _ _ q24)
   have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 2) _ (@Tropic.Mag.times q6 _ _ _ (@Tropic.Mag.weak q6 _ _ _ q7 _ q18 _ _ q23 (@Tropic.Step.cost_lb q6 q7) q17 (@Tropic.Mag.twoMark q6 _)) 2)
   have q29 := fun (q3 : (¬Scale.Mod G (warm ^ 2) :)) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q6 _ 2 _ 13 rfl rfl) q3 q9 _ (Tropic.Mag.plus _ _ _ _ q22 _ q26) (@Tropic.checked q6 _ _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q14 q27) :)
   have q30 := Classical.byContradiction q29
   let q31 := Scale.res' G (warm ^ 2) q30 * Ray.tr Z
   let q32 := Q 505000000
   let q34 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q35 := Tropic.Step.one q34
   have q36 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 510000000 rfl
   have q37 := @Iff.mp _ (¬Tropic.Cmp q34 q32 (Q 510000000) q35) (@Iff.refl _) (Q_gap q36)
   have q38 := Tropic.Step.cmp_link q34 (Scale.v G) (Q 510000000) q35 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q37)
   let q39 := Scale.R.val (Scale.res G q32)
   let q40 := q32 - q39
   let q41 := q2 - q31
   let q42 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q41) (@Scale.R.val G 0)
   let q43 := Tropic.Step.zero q34
   let q44 := Tropic.Op.sub q34 q42 q43
   have q45 := instHFiniteHFin N
   let q46 := ravg fun i => tap d (ipair spare i) plus Z
   let q47 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q46 - q31)) (@Scale.R.val G 0)
   let q48 := Scale.R.val q46 - Scale.R.val q2
   let q49 := Q 500000000
   let q50 := Scale.R.val (Scale.res G q49)
   let q51 := Tropic.Step.cost q34 q50
   let q52 := q49 - q50
   let q53 : (Tropic.Basis q34) := { base := 25, env := Tropic.fork q34 12 (Tropic.fork q34 5 (Tropic.fork q34 2 (Tropic.fork q34 0 (fun h => q40) (Tropic.fork q34 1 (fun h => q35) fun h => q32)) (Tropic.fork q34 3 (fun h => Q 510000000)
                                       (Tropic.fork q34 4 (fun h => Tropic.Step.cost q34 q32) fun h => q39))) (Tropic.fork q34 8 (Tropic.fork q34 6 (fun h => q44) (Tropic.fork q34 7 (fun h => q43) fun h => q42)) (Tropic.fork q34 10
                                       (Tropic.fork q34 9 (fun h => q47) fun h => Scale.R.val q2 - Scale.R.val q31) (Tropic.fork q34 11 (fun h => Scale.R.val (Scale.res' G (warm ^ 2) q30) * Scale.R.val (Ray.tr Z)) fun h =>
                                       Scale.R.val q2)))) (Tropic.fork q34 18 (Tropic.fork q34 15 (Tropic.fork q34 13 (fun h => Tropic.Op.sub q34 q42 (Scale.R.val q2 - Scale.R.val q31)) (Tropic.fork q34 14 (fun h =>
     Scale.R.val q46 - Scale.R.val q31) fun h => Scale.R.val q46)) (Tropic.fork q34 16 (fun h => Tropic.Op.sub q34 q47 (Scale.R.val q46 - Scale.R.val q31)) (Tropic.fork q34 17 (fun h => q48) fun h => q51))) (Tropic.fork q34 21
     (Tropic.fork q34 19 (fun h => q49) (Tropic.fork q34 20 (fun h => q50) fun h => Tropic.Step.cost q34 q49)) (Tropic.fork q34 23 (Tropic.fork q34 22 (fun h => q7) fun h => Tropic.Step.cost q34 q7) (Tropic.fork q34 24 (fun h =>
     Tropic.Step.cost q34 q39) fun h => q52)))) }
   have q54 := Tropic.spot_intro q34 q53 3 (Q 510000000) 25 rfl rfl
   have q55 := Tropic.Mag.weak _ _ _ _ _ _ q54 _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q37) (@Tropic.Mag.rightMark q34 _ q32 _ (@Tropic.Mag.rootMark q34 _))
   have q56 := Tropic.checked q34 q53 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 3))))) 25 rfl rfl
   have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) _ _ q54 q37 q38 _ q55 q56
   have q58 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 505000000 rfl
   have q59 := @Iff.mp _ (¬Tropic.Cmp q34 q7 q32 q35) (@Iff.refl _) (Q_gap q58)
   let q60 := Tropic.Step.two q34
   have q61 := Tropic.spot_intro q34 q53 4 (Tropic.Step.cost q34 q32) 25 rfl rfl
   have q62 := Tropic.Mag.twoMark q34 (Tropic.Mag.join q34 q32 (Scale.v G))
   have q63 := Tropic.Mag.weak _ _ _ q60 _ _ (Tropic.spot_intro q34 q53 2 q32 25 rfl rfl) _ _ q61 (Tropic.Step.cost_lb q34 q32) (Tropic.Step.cmp_z _ _ _ _ q59) q62
   have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q34 q53 _ q32 _ (@Tropic.spot_intro q34 q53 4 _ 25 rfl rfl) (@Tropic.Mag.leftMark q34 _ q32 _ (@Tropic.Mag.rootMark q34 _))) _ q63
   have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q34 q53 _ _ (@Tropic.Mag.ofOne q34 q53 _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl))) _ q64
   have q68 := fun (q33 : ¬Tropic.Cmp q34 (Scale.v G) q32 q35) => have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 2 q32 25 rfl rfl) q33 q38 _ q65
     (@Tropic.checked q34 q53 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q66) :)
   have q69 := Tropic.Op.impApp _ _ (@Scale.res_approx G q32) (Classical.byContradiction q68)
   have q70 := @Iff.mp _ (¬Tropic.Cmp q34 (Scale.v G) q35 q40) (@Iff.refl _) q69
   have q82 := Tropic.Lin.ofZero _ _ true q50 _ (@Tropic.Lin.rzNeg q34 q53 _ (@Tropic.Lin.radd q34 q53 q52 _ (Tropic.spot_intro q34 q53 25 q52 25 rfl rfl) q50 _ (Tropic.spot_intro q34 q53 20 q50 25 rfl rfl) q49 _
     (Tropic.spot_intro q34 q53 19 q49 25 rfl rfl) (@Tropic.Op.subRow q34 q49 q50)))
   have q85 := @Plays.tap_avg _ qi1 _ _ _ _ p _ (@mean _ qi1 _ _ _ _ h p spare plus) _ cal z
   have q87 := fun (q84 : Tropic.Cmp q34 q39 q35 q48) => Iff.mp (@Iff.refl _) q85 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q84)
   have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q34 q53 _ _ (@Tropic.spot_intro q34 q53 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q34 q53 10 _ 25 rfl rfl) q42 _ (@Tropic.spot_intro q34 q53 8 q42 25 rfl rfl)
     (@Tropic.Op.subRow q34 q42 _)) _ (@Tropic.Lin.rzNeg q34 q53 _ (@Tropic.Lin.radd q34 q53 q44 _ (Tropic.spot_intro q34 q53 6 q44 25 rfl rfl) q43 _ (@Tropic.spot_intro q34 q53 7 q43 25 rfl rfl) q42 _
     (@Tropic.spot_intro q34 q53 8 q42 25 rfl rfl) (@Tropic.Op.subRow q34 q42 q43)))
   have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q34 q53 _ (@Tropic.Lin.radd q34 q53 _ _ (@Tropic.spot_intro q34 q53 10 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q34 q53 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q34 q53 12 _ 25 rfl rfl)
     (@Tropic.Op.subRow q34 _ _))) _ q89
   have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q34 q53 _ (@Tropic.Lin.radd q34 q53 _ _ (@Tropic.spot_intro q34 q53 16 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q34 q53 14 _ 25 rfl rfl) q47 _
     (@Tropic.spot_intro q34 q53 9 q47 25 rfl rfl) (@Tropic.Op.subRow q34 q47 _))) _ (@Tropic.Lin.rzNeg q34 q53 _ (@Tropic.Lin.radd q34 q53 q48 _ (Tropic.spot_intro q34 q53 17 q48 25 rfl rfl) _ _
     (@Tropic.spot_intro q34 q53 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q34 q53 15 _ 25 rfl rfl) (@Tropic.Op.subRow q34 _ _)))
   have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q34 q53 _ _ (@Tropic.spot_intro q34 q53 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q34 q53 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q34 q53 15 _ 25 rfl rfl)
     (@Tropic.Op.subRow q34 _ _)) _ q91
   have q93 := Tropic.Lin.ofZero _ _ true q44 _ (Tropic.Lin.rzPlus _ _ _ q90 _ q92)
   have q94 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q43)
   have q95 := Tropic.Lin.ofGood _ _ _ q44 _ _ _ (Tropic.spot_intro q34 q53 7 q43 25 rfl rfl) q94
   have q98 := Tropic.Lin.ofZero _ _ false q42 _ (@Tropic.Lin.rzNeg q34 q53 _ (@Tropic.Lin.radd q34 q53 q44 _ (Tropic.spot_intro q34 q53 6 q44 25 rfl rfl) q43 _ (Tropic.spot_intro q34 q53 7 q43 25 rfl rfl) q42 _
     (Tropic.spot_intro q34 q53 8 q42 25 rfl rfl) (@Tropic.Op.subRow q34 q42 q43)))
   have q99 := Tropic.Lin.ofGood _ _ false q42 false _ _ (Tropic.spot_intro q34 q53 7 q43 25 rfl rfl) rfl
   have q115 := fun (q113 : Tropic.Cmp q34 q50 q35 q47) => Iff.mp (@Iff.refl _) k (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q113)
   have q124 := Tropic.Lin.ofGood _ _ true q44 false _ _ (@Tropic.spot_intro q34 q53 16 _ 25 rfl rfl) (@Tropic.Op.maxX q34 _ q43)
   have q136 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl)
   have q137 := Tropic.Mag.ofUnit _ _ q60 _ (Tropic.Mag.negUnit _ _ _ q136)
   have q140 := fun (q138 : Tropic.Good q34 false false q51) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q138)
   have q147 := fun (q145 : Tropic.Good q34 false false q49) => @Iff.mp (0 < q49) (¬Tropic.Good q34 true true q49) (Tropic.Op.ltNot q34 q43 q49) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q34 q49 true q145)
   have q152 := @Iff.mp _ (¬Tropic.Cmp q34 q60 q49 q35) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q153 := Tropic.checked q34 q53 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 20))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))))))) 25 rfl rfl
   have q156 := Tropic.Mag.twoMark q34 (Tropic.Mag.join q34 (Tropic.Mag.join q34 q39 q49) q7)
   have q158 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q34 q53 21 _ 25 rfl rfl) (@Tropic.Mag.rightMark q34 _ q39 q49 (@Tropic.Mag.leftMark q34 _ _ q7 (@Tropic.Mag.rootMark q34 _)))
   have q164 := @Nat.le_of_ble_eq_true (Nat.succ 500000000) 501000000 rfl
   have q165 := @Iff.mp _ (¬Tropic.Cmp q34 q49 q7 q35) (@Iff.refl _) (Q_gap q164)
   have q166 := Tropic.Mag.weak _ _ _ q60 _ _ (Tropic.spot_intro q34 q53 22 q7 25 rfl rfl) _ _ (@Tropic.spot_intro q34 q53 23 _ 25 rfl rfl) (Tropic.Step.cost_lb q34 q7) (Tropic.Step.cmp_z _ _ _ _ q165) q156
   have q167 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q34 q53 _ q7 _ (@Tropic.spot_intro q34 q53 23 _ 25 rfl rfl) (@Tropic.Mag.rightMark q34 _ _ q7 (@Tropic.Mag.rootMark q34 _))) _ q166
   have q168 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q34 q53 _ _ q136) _ q167
   have q169 := Tropic.checked q34 q53 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 23))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))))))) 25 rfl rfl
   have q170 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 22 q7 25 rfl rfl) q165 q38 _ q168 q169
   have q171 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q34 q53 24 _ 25 rfl rfl) (@Tropic.Mag.leftMark q34 _ q39 q49 (@Tropic.Mag.leftMark q34 _ _ q7 (@Tropic.Mag.rootMark q34 _)))
   have q172 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q34 q53 _ _ q136) _ q171
   have q183 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q136)
   have q184 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q34 q53 18 q51 25 rfl rfl)
   have q195 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 19 q49 25 rfl rfl) q152 q38
   have q197 := Tropic.checked q34 q53 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19)))))) 25 rfl rfl
   have q202 := Tropic.spot_intro q34 q53 21 (Tropic.Step.cost q34 q49) 25 rfl rfl
   have q203 := Tropic.Mag.rootMark q34 (Tropic.Mag.join q34 (Tropic.Mag.join q34 q7 (Scale.v G)) q49)
   have q204 := Tropic.Mag.marked _ _ _ _ _ q202 (Tropic.Mag.rightMark _ _ _ _ q203)
   have q205 := Tropic.Mag.twoMark q34 (Tropic.Mag.join q34 (Tropic.Mag.join q34 q7 (Scale.v G)) q49)
   have q206 := Tropic.Mag.weak _ _ _ q60 _ _ (Tropic.spot_intro q34 q53 19 q49 25 rfl rfl) _ _ q202 (Tropic.Step.cost_lb q34 q49) q147 q205
   have q207 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q34 q53 _ _ q136) _ (Tropic.Mag.plus _ _ _ _ q204 _ q206)
   have q209 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q34 q53 _ q7 _ (@Tropic.spot_intro q34 q53 23 _ 25 rfl rfl) (@Tropic.Mag.leftMark q34 _ q7 _ (@Tropic.Mag.leftMark q34 _ _ q49 q203))) _ (@Tropic.Mag.weak q34 q53 _ q60 q7 _
     (Tropic.spot_intro q34 q53 22 q7 25 rfl rfl) _ _ (@Tropic.spot_intro q34 q53 23 _ 25 rfl rfl) (Tropic.Step.cost_lb q34 q7) (Tropic.Step.cmp_z _ _ _ _ q165) q205)
   have q210 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q34 q53 _ _ q136) _ q209
   have q211 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 22 q7 25 rfl rfl) q165 q38 _ q210 q169
   have q223 := fun (q1 : ¬AlmostLE (wGoal G) q2 q31) => have q103 := (fun (q102 : ¬Grow (wGoal G) 1 (max q41 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q102) :); have q104 := (@Iff.mp _ (Tropic.Cmp q34 q50 q35 q42) (@RTrop.grow G _ _ _)
     (Classical.byContradiction q103) :); have q106 := (fun (q97 : ¬Tropic.Cmp q34 q60 q42 q44) => have q100 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q34 q53 6 q44 25 rfl rfl) q97 :);
     have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 7)) q99 (Tropic.Pack.spot (Nat.pow 25 6)) q100 :); (Tropic.Lin.finish q34 q53 false q42 false (Tropic.Pack.spot (Nat.pow 25 8))
     (Tropic.spot_intro q34 q53 8 q42 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q101) 0 (@Tropic.checked q34 q53 _ 25 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q104 q38) :) :);
     have q108 := (fun (q96 : ¬Tropic.Good q34 false false (Tropic.Op.sub q34 q42 (Scale.R.val q2 - Scale.R.val q31))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) (Tropic.Step.cmp_link _ _ _ _ q104 q38)
     (@Tropic.Op.maxComp q34 _ q43 q96) :); have q109 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q108) :); have q110 := (Tropic.Lin.ofGood _ _ _ q44 _ _ _ (@Tropic.spot_intro q34 q53 13 _ 25 rfl rfl) q109 :);
     have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 7)) q95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) q110 :); have q116 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106)
     (Tropic.Step.cmp_link _ _ _ _ q104 q38) :); have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 8 q42 25 rfl rfl) q104 q38 (Tropic.Mag.rootMark q34 q50) :);
     have q121 := (fun (q112 : Tropic.Promo q34 true q44 q47) => have q117 := (Tropic.Step.cmp_link _ q60 _ _ (Tropic.Step.promo_cmp _ _ _ _ q112) q116 :); have q119 := (Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.plus q34 q53 q50 _
     (@Tropic.Mag.weak q34 q53 q50 q60 q42 _ (Tropic.spot_intro q34 q53 8 q42 25 rfl rfl) q44 _ (Tropic.spot_intro q34 q53 6 q44 25 rfl rfl) (Classical.byContradiction q106) (Tropic.Step.cmp_link _ _ _ _ q104 q38)
     (@Tropic.Mag.twoMark q34 q50)) _ (@Tropic.Mag.weak q34 q53 q50 q60 q44 _ (Tropic.spot_intro q34 q53 6 q44 25 rfl rfl) q47 _ (Tropic.spot_intro q34 q53 9 q47 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q112) q116
     (@Tropic.Mag.twoMark q34 q50))) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q34 q53 9 q47 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) q115 q117 _ q119 (@Tropic.checked q34 q53 _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ q120 :) :); have q122 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q34 q53 9 q47 25 rfl rfl) q121 :); have q131 := (fun (q128 : Tropic.Good q34 true true q44) =>
     have q129 := (Tropic.Step.sign_zero _ q44 (@Tropic.Op.maxY q34 _ q43) q128 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) (Tropic.Step.cmp_link _ _ _ _ q104 q38) q129 :) :); have q133 := (fun
     (q88 : ¬Tropic.Promo q34 false q44 q48) => have q123 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q34 q53 17 q48 25 rfl rfl) q88 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 16)) q124
     (Tropic.Pack.spot (Nat.pow 25 17)) q123 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q122 _ q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q93 _ q111) _ q126 :); (Tropic.Lin.finish q34 q53 true q44 true (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q34 q53 6 q44 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6))
     (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 16)) (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 16)) (Tropic.Pack.spot (Nat.pow 25 17))))) q127 0
     (@Tropic.checked q34 q53 _ 25 rfl rfl) q131 :) :); have q134 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q133) :); have q213 := (fun (q72 : Tropic.Promo q34 true q32 q39) => have q73 := (Tropic.Step.cmp_link _ q60 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q72) (Tropic.Step.cmp_z _ _ _ _ q59) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q34 q53 5 q39 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) (@Scale.R.mod G
     (Scale.res G q32)) q73 (@Tropic.Mag.rightMark q34 _ q7 _ (@Tropic.Mag.leftMark q34 _ _ q49 (@Tropic.Mag.rootMark q34 _))) :); have q75 := (Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.weak q34 q53 _ q60 q32 _
     (Tropic.spot_intro q34 q53 2 q32 25 rfl rfl) q39 _ (Tropic.spot_intro q34 q53 5 q39 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q72) (Tropic.Step.cmp_z _ _ _ _ q59) (@Tropic.Mag.twoMark q34 _)) :);
     have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 2 q32 25 rfl rfl) q59 q38 _ q75 (@Tropic.checked q34 q53 _ 25 rfl rfl) :);
     have q173 := (Tropic.Mag.plus _ _ _ _ q172 _ (@Tropic.Mag.plus q34 q53 _ _ (@Tropic.Mag.weak q34 q53 _ q60 q39 _ (Tropic.spot_intro q34 q53 5 q39 25 rfl rfl) _ _ (@Tropic.spot_intro q34 q53 24 _ 25 rfl rfl)
     (@Tropic.Step.cost_lb q34 q39) q73 q156) _ (@Tropic.Mag.weak q34 q53 _ q60 q32 _ (Tropic.spot_intro q34 q53 2 q32 25 rfl rfl) q39 _ (Tropic.spot_intro q34 q53 5 q39 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q72)
     (Tropic.Step.cmp_z _ _ _ _ q59) q156)) :); have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 2 q32 25 rfl rfl) q59 q38 _ q173
     (@Tropic.checked q34 q53 _ 25 rfl rfl) :); have q199 := (fun (q78 : ¬Tropic.Cmp q34 (Scale.v G) q35 q52) => have q187 := (fun (q80 : Tropic.Promo q34 true q49 q50) => have q148 := (Tropic.Step.cmp_link _ q60 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q80) q147 :); have q149 := (Tropic.Mag.weak _ _ _ q60 _ _ (Tropic.spot_intro q34 q53 20 q50 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 18 q51 25 rfl rfl) (Tropic.Step.cost_lb q34 q50) q148
     (Tropic.Mag.rootMark q34 q60) :); have q150 := (Tropic.Mag.weak _ _ _ q60 _ _ (Tropic.spot_intro q34 q53 19 q49 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 20 q50 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q80) q147
     (Tropic.Mag.rootMark q34 q60) :); have q155 := (fun (q135 : Tropic.Cmp q34 q60 q51 q35) => have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q34 q53 18 q51 25 rfl rfl) _ _
     (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) q135 q140 (Tropic.Mag.rootMark q34 q60) :); have q142 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q34 q53 18 q51 25 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q137 _ q141)
     (@Tropic.checked q34 q53 _ 25 rfl rfl) :); have q143 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q34 q53 18 q51 25 rfl rfl) q142 :); have q144 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q60 _ q136) _ q143 :);
     have q151 := (Tropic.Mag.plus _ _ _ _ q144 _ (Tropic.Mag.plus _ _ _ _ q149 _ q150) :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) _ _
     (Tropic.spot_intro q34 q53 19 q49 25 rfl rfl) q152 q38 _ q151 q153 :); (Tropic.Mag.finish _ _ q154 :) :); have q157 := (Tropic.Mag.weak _ _ _ q60 _ _ (Tropic.spot_intro q34 q53 18 q51 25 rfl rfl) _ _
     (Tropic.spot_intro q34 q53 20 q50 25 rfl rfl) (Tropic.Step.cost_ub _ _ q155) q140 q156 :); have q176 := (fun (q83 : Tropic.Cmp q34 q60 q50 q49) => have q159 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q157 _ q158) _
     (@Tropic.Mag.plus q34 q53 _ _ (@Tropic.Mag.weak q34 q53 _ q60 q49 _ (Tropic.spot_intro q34 q53 19 q49 25 rfl rfl) _ _ (@Tropic.spot_intro q34 q53 21 _ 25 rfl rfl) (@Tropic.Step.cost_lb q34 q49) q147 q156) _
     (@Tropic.Mag.weak q34 q53 _ q60 q50 _ (Tropic.spot_intro q34 q53 20 q50 25 rfl rfl) q49 _ (Tropic.spot_intro q34 q53 19 q49 25 rfl rfl) q83 q148 q156)) :); have q160 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q34 q53 18 q51 25 rfl rfl) _ q159 (@Tropic.checked q34 q53 _ 25 rfl rfl) :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) _ _
     (Tropic.spot_intro q34 q53 8 q42 25 rfl rfl) q104 q38 q160 :); have q162 := (Tropic.Mag.plus _ _ _ _ q161 _ (@Tropic.Mag.plus q34 q53 _ _ (@Tropic.Mag.weak q34 q53 _ q60 q42 _ (Tropic.spot_intro q34 q53 8 q42 25 rfl rfl) q44 _
     (Tropic.spot_intro q34 q53 6 q44 25 rfl rfl) (Classical.byContradiction q106) (Tropic.Step.cmp_link _ _ _ _ q104 q38) q156) _ (@Tropic.Mag.weak q34 q53 _ q60 q44 _ (Tropic.spot_intro q34 q53 6 q44 25 rfl rfl) q48 _
     (Tropic.spot_intro q34 q53 17 q48 25 rfl rfl) q134 q116 q156)) :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q34 q53 17 q48 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) q87
     (Tropic.Step.cmp_link _ q60 _ _ q134 q116) _ q162 (@Tropic.checked q34 q53 _ 25 rfl rfl) :); have q175 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q163 q170) q174 :); (Tropic.Mag.finish _ _ q175 :) :);
     have q177 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q34 q53 19 q49 25 rfl rfl) q176 :); have q181 := (fun (q81 : ¬Tropic.Promo q34 false q50 q52) => have q178 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q34 q53 25 q52 25 rfl rfl) q81 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))) q177 (Tropic.Pack.spot (Nat.pow 25 25)) q178 :); (Tropic.Lin.finish q34 q53 true q50 true
     (Tropic.Pack.spot (Nat.pow 25 20)) (Tropic.spot_intro q34 q53 20 q50 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 25)) (Tropic.Pack.spot (Nat.pow 25 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))) (Tropic.Pack.spot (Nat.pow 25 25)))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q179) 0
     (@Tropic.checked q34 q53 _ 25 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q80) :) :); have q182 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q181) :); have q185 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q183 _ q184) _ (@Tropic.Mag.plus q34 q53 _ _ (@Tropic.Mag.weak q34 q53 _ q60 q51 _ (Tropic.spot_intro q34 q53 18 q51 25 rfl rfl) q50 _ (Tropic.spot_intro q34 q53 20 q50 25 rfl rfl)
     (Tropic.Step.cost_ub _ _ q155) q140 (@Tropic.Mag.twoMark q34 _)) _ (@Tropic.Mag.weak q34 q53 _ q60 q50 _ (Tropic.spot_intro q34 q53 20 q50 25 rfl rfl) q52 _ (Tropic.spot_intro q34 q53 25 q52 25 rfl rfl) q182 q148
     (@Tropic.Mag.twoMark q34 _))) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q34 q53 25 q52 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) q78 (Tropic.Step.cmp_link _ q60 _ _ q182 q148) _ q185
     (@Tropic.checked q34 q53 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q186 :) :); have q188 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q34 q53 20 q50 25 rfl rfl) q187 :); have q193 := (fun
     (q79 : ¬Tropic.Promo q34 true q49 q52) => have q189 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q34 q53 25 q52 25 rfl rfl) q79 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 20))) q188 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 25))) q189 :); have q191 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q34 q53 _ q49 _ (@Tropic.Lin.radd q34 q53 q52 _
     (Tropic.spot_intro q34 q53 25 q52 25 rfl rfl) q50 _ (@Tropic.spot_intro q34 q53 20 q50 25 rfl rfl) q49 _ (Tropic.spot_intro q34 q53 19 q49 25 rfl rfl) (@Tropic.Op.subRow q34 q49 q50))) _ q190 :);
     (Tropic.Lin.finish q34 q53 true q49 true (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.spot_intro q34 q53 19 q49 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 25)) (Tropic.Pack.spot
     (Nat.pow 25 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 25))))) q191 0
     (@Tropic.checked q34 q53 _ 25 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q34 q43 q49) (@And.left _ _ (@Q_large _))) :) :); have q194 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q193) :);
     have q196 := (Tropic.Mag.weak _ _ _ q60 _ _ (Tropic.spot_intro q34 q53 19 q49 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 25 q52 25 rfl rfl) q194 q147 (Tropic.Mag.twoMark q34 (Scale.v G)) :);
     have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q34 q53 25 q52 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) q78 (Tropic.Step.cmp_link _ q60 _ _ q194 q147) _
     (Tropic.Mag.plus _ _ _ _ q195 _ q196) q197 :); (Tropic.Mag.finish _ _ q198 :) :); have q201 := (fun (q77 : Tropic.Cmp q34 (Scale.v G) q49 q35) => @Iff.mp _ (¬Tropic.Cmp q34 (Scale.v G) q35 q52) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx G q49) q77) (Classical.byContradiction q199) :); have q208 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) _ _ (Tropic.spot_intro q34 q53 19 q49 25 rfl rfl) q201 q38 _ q207
     (@Tropic.checked q34 q53 _ 25 rfl rfl) :); have q212 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q76 q208) q211 :); (Tropic.Mag.finish _ _ q212 :) :); have q214 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q34 q53 5 q39 25 rfl rfl) q213 :); have q219 := (fun (q71 : ¬Tropic.Promo q34 true q32 q40) => have q215 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q34 q53 0 q40 25 rfl rfl) q71 :);
     have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q214 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q215 :); have q217 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q34 q53 _ q32 _
     (@Tropic.Lin.radd q34 q53 q40 _ (@Tropic.spot_intro q34 q53 0 q40 25 rfl rfl) q39 _ (@Tropic.spot_intro q34 q53 5 q39 25 rfl rfl) q32 _ (Tropic.spot_intro q34 q53 2 q32 25 rfl rfl) (@Tropic.Op.subRow q34 q32 q39))) _ q216 :);
     (Tropic.Lin.finish q34 q53 true q32 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q34 q53 2 q32 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot
     (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))))) q217 0
     (@Tropic.checked q34 q53 _ 25 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q34 q43 q32) (@And.left _ _ (@Q_large _))) :) :); have q220 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q219) :);
     have q221 := (Tropic.Step.cmp_link _ q60 _ _ q220 (Tropic.Step.cmp_z _ _ _ _ q59) :); have q222 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q70 q221 _
     (@Tropic.Mag.plus q34 q53 _ _ (@Tropic.Mag.strong q34 q53 _ q7 q35 _ (Tropic.spot_intro q34 q53 1 q35 25 rfl rfl) q32 _ (Tropic.spot_intro q34 q53 2 q32 25 rfl rfl) q59 q38) _ (@Tropic.Mag.weak q34 q53 _ q60 q32 _
     (Tropic.spot_intro q34 q53 2 q32 25 rfl rfl) q40 _ (Tropic.spot_intro q34 q53 0 q40 25 rfl rfl) q220 (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.twoMark q34 (Scale.v G)))) (@Tropic.checked q34 q53 _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ q222 :)
   exact Classical.byContradiction q223)

/-- Compare normalized threshold with warm². Indeed for Z bit of
raw at t with mass m: Vane pairing Z between m times threshold and m times
warm² (upper bound through wGoal), and trace at most threshold plus that pairing. -/
theorem First.inspect (h : d.First) (p : d.Plays)
    (t : ℝˢ) (n : 0 ≤ divisor.val*t) (m : G.Mod (divisor.val*t)) :
    G.res (Q 1000)⁻¹ ≤ₐ[wGoal G] G.res' (divisor.val*t) m +
        G.res' (warm^2) (by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1
                             have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 507000000) (Q 509000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                             have q6 := Tropic.Step.cmp_link q4 (Scale.v polish) (Q 509000000) (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                             have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                             have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509000000) (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q7)
                             let q9 := Q 501000000
                             have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 509000000) (Scale.v G)) q9) (Q 506000000)) (Q 507000000))
                             have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                             have q12 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                             have q13 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 1 (Q 510000000) 13 rfl rfl
                             have q14 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 0 (Tropic.Step.one q4) 13 rfl rfl
                             have q15 := Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q14 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) q12
                             have q16 := Tropic.checked q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                 (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4
                               (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
                             have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q13 q8 q6 _ q15 q16
                             have q20 := fun (q18 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q9) (@And.left _ _ (@Q_large _))
                               (Tropic.Step.of_zero q4 q9 true q18)
                             have q21 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 3 q9 13 rfl rfl
                             have q22 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 2 (warm ^ 2 :) 13 rfl rfl
                             have q23 := Tropic.Mag.ofPow _ _ _ _ q21 _ _ q22 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (warm ^ 2 :)) q20
                             have q24 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 509000000) (Scale.v G)) q9) (Q 506000000)) (Q 507000000)) _ q23
                             have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q14)) _ q24
                             have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ _ _ (@Tropic.Mag.marked q4 _ _ q9 _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q9 q11)) 2) _ (@Tropic.Mag.times q4 _ _ _
                               (@Tropic.Mag.weak q4 _ _ _ q9 _ q21 _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) (@Tropic.Step.cost_lb q4 q9) q20 (@Tropic.Mag.twoMark q4 _)) 2)
                             have q28 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 506000000 rfl
                             have q29 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (Q 506000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q28)
                             let q30 := Tropic.Step.two q4
                             have q31 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 5 (Q 506000000) 13 rfl rfl
                             have q32 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 6 (Tropic.Step.cost q4 (Q 506000000)) 13 rfl rfl
                             have q33 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 509000000) (Scale.v G)) q9) (Q 506000000)) (Q 507000000))
                             have q34 := Tropic.Mag.weak _ _ _ q30 _ _ q31 _ _ q32 (Tropic.Step.cost_lb q4 (Q 506000000)) (Tropic.Step.cmp_z _ _ _ _ q29) q33
                             have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 6 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10))) _ q34
                             have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q14)) _ q35
                             have q37 := Tropic.checked q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                 (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4
                               (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) 13 rfl rfl
                             have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q31 q29 q6 _ q36 q37
                             have q40 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 507000000 rfl
                             have q41 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 506000000) (Q 507000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q40)
                             have q42 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 7 (Q 507000000) 13 rfl rfl
                             have q43 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 8 (Tropic.Step.cost q4 (Q 507000000)) 13 rfl rfl
                             have q44 := Tropic.Mag.weak _ _ _ q30 _ _ q42 _ _ q43 (Tropic.Step.cost_lb q4 (Q 507000000)) (Tropic.Step.cmp_z _ _ _ _ q41) q33
                             have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 8 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q10)) _ q44
                             have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q14)) _ q45
                             have q47 := Tropic.checked q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                 (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4
                               (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))) 13 rfl rfl
                             have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q42 q41 q6 _ q46 q47
                             have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q14)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 10 _ 13 rfl rfl)
                               (@Tropic.Mag.leftMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11))) _ (@Tropic.Mag.weak q4 _ _ q30 _ _ (@Tropic.spot_intro q4 _ 9 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 10 _ 13 rfl rfl)
                               (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q5) q33))
                             have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 9 _ 13 rfl rfl) q5 q6 _ q49 (@Tropic.checked q4 _ _ 13 rfl rfl)
                             have q52 := fun (q1 : (¬Scale.Mod G (warm ^ 2) :)) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) q1 q6 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26)
                               (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q39 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q27) q38 :); have q51 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q48) q50 :);
                               (Tropic.Mag.finish _ _ q51 :)
                             exact Classical.byContradiction q52)) * ((d.raw plus).cut t).dim ∧
    G.res' (divisor.val*t) m * ((d.raw plus).cut t).dim ≤ₐ[wGoal G]
        G.res' (warm^2) (by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1
                             have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 507000000) (Q 509000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                             have q6 := Tropic.Step.cmp_link q4 (Scale.v polish) (Q 509000000) (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                             have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                             have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509000000) (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q7)
                             let q9 := Q 501000000
                             have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 509000000) (Scale.v G)) q9) (Q 506000000)) (Q 507000000))
                             have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                             have q12 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                             have q13 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 1 (Q 510000000) 13 rfl rfl
                             have q14 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 0 (Tropic.Step.one q4) 13 rfl rfl
                             have q15 := Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q14 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) q12
                             have q16 := Tropic.checked q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                 (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4
                               (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
                             have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q13 q8 q6 _ q15 q16
                             have q20 := fun (q18 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q9) (@And.left _ _ (@Q_large _))
                               (Tropic.Step.of_zero q4 q9 true q18)
                             have q21 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 3 q9 13 rfl rfl
                             have q22 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 2 (warm ^ 2 :) 13 rfl rfl
                             have q23 := Tropic.Mag.ofPow _ _ _ _ q21 _ _ q22 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (warm ^ 2 :)) q20
                             have q24 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 509000000) (Scale.v G)) q9) (Q 506000000)) (Q 507000000)) _ q23
                             have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q14)) _ q24
                             have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ _ _ (@Tropic.Mag.marked q4 _ _ q9 _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q9 q11)) 2) _ (@Tropic.Mag.times q4 _ _ _
                               (@Tropic.Mag.weak q4 _ _ _ q9 _ q21 _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) (@Tropic.Step.cost_lb q4 q9) q20 (@Tropic.Mag.twoMark q4 _)) 2)
                             have q28 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 506000000 rfl
                             have q29 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (Q 506000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q28)
                             let q30 := Tropic.Step.two q4
                             have q31 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 5 (Q 506000000) 13 rfl rfl
                             have q32 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 6 (Tropic.Step.cost q4 (Q 506000000)) 13 rfl rfl
                             have q33 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 509000000) (Scale.v G)) q9) (Q 506000000)) (Q 507000000))
                             have q34 := Tropic.Mag.weak _ _ _ q30 _ _ q31 _ _ q32 (Tropic.Step.cost_lb q4 (Q 506000000)) (Tropic.Step.cmp_z _ _ _ _ q29) q33
                             have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 6 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10))) _ q34
                             have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q14)) _ q35
                             have q37 := Tropic.checked q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                 (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4
                               (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) 13 rfl rfl
                             have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q31 q29 q6 _ q36 q37
                             have q40 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 507000000 rfl
                             have q41 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 506000000) (Q 507000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q40)
                             have q42 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 7 (Q 507000000) 13 rfl rfl
                             have q43 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                    (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h =>
                               Tropic.Step.cost q4 (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) 8 (Tropic.Step.cost q4 (Q 507000000)) 13 rfl rfl
                             have q44 := Tropic.Mag.weak _ _ _ q30 _ _ q42 _ _ q43 (Tropic.Step.cost_lb q4 (Q 507000000)) (Tropic.Step.cmp_z _ _ _ _ q41) q33
                             have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 8 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q10)) _ q44
                             have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q14)) _ q45
                             have q47 := Tropic.checked q4 (({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2)
                                                                 (Tropic.fork q4 3 (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 506000000) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4
                               (Q 506000000)) fun h => Q 507000000)) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Q 507000000)) (Tropic.fork q4 9 (fun h => Q 509000000) fun h => Tropic.Step.cost q4
                               (Q 509000000)))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))) 13 rfl rfl
                             have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q42 q41 q6 _ q46 q47
                             have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q14)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 10 _ 13 rfl rfl)
                               (@Tropic.Mag.leftMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11))) _ (@Tropic.Mag.weak q4 _ _ q30 _ _ (@Tropic.spot_intro q4 _ 9 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 10 _ 13 rfl rfl)
                               (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q5) q33))
                             have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 9 _ 13 rfl rfl) q5 q6 _ q49 (@Tropic.checked q4 _ _ 13 rfl rfl)
                             have q52 := fun (q1 : (¬Scale.Mod G (warm ^ 2) :)) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) q1 q6 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26)
                               (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q39 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q27) q38 :); have q51 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q48) q50 :);
                               (Tropic.Mag.finish _ _ q51 :)
                             exact Classical.byContradiction q52)) * ((d.raw plus).cut t).dim := by
  let X := d.raw plus
  let Z := X.bend (probe G t)
  have w := d.path_wave spare spread plus N
  have cal : d.bay.Cal Z := by
    refine w.beam.fst.bendZ ?_ w.fst
    intro x; dsimp [probe]; intros; split <;> (first
                                               | (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                  let q4 := Tropic.Step.one q3
                                                  let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                  have q6 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                                                  have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (Q 507000000) (Q 509000000) q4) (@Iff.refl _) (Q_gap q6)
                                                  have q8 := Tropic.Step.cmp_link q3 (Scale.v polish) (Q 509000000) q4 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                  have q10 := fun (q1 : ¬Grow (Scale.R.val (peak G)) 1 1) => have q9 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _
                                                    (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q8 _ (Tropic.Mag.zero q3 q5 (Scale.R.val (peak G))) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q9 :)
                                                  exact Classical.byContradiction q10)
                                               | (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                  have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                  have q6 := fun (q1 : ¬Grow (Scale.R.val (peak G)) 0 1) => Tropic.Step.cmp_z q3 (Scale.R.val (peak G)) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                  exact Classical.byContradiction q6))
  have z : Pale Z := by
    intro a; dsimp [Z,_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Player.Gain.open_on, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val]; 
                                (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → 0 ≤ (probe G t).run x ∧ (probe G t).run x ≤ 1 from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q1 := @Obj.Stage.Eval.x G κ C (E.V a) (X.val a) (X.val a) (Obj.stageOf (X.val a) (X.val a))
                                    have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (probe G t)) (@Curve.mod G (probe G t)) (@Curve.legal G (probe G t))
                                    have q3 := Obj.Stage.Two.goal (Obj.Stage.Eval.within_iff q2 0 1)
                                    exact Obj.Stage.finish _ q3 q0))
    intros; dsimp [probe]; split <;> (first
                                      | (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                         let q4 := Tropic.Step.one q3
                                         let q5 := Tropic.Op.sub q3 q4 q4
                                         have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q5) fun h => q4 }) 0 q5 5 rfl rfl
                                         have q7 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q5) fun h => q4 }) 1 q4 5 rfl rfl
                                         have q8 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q7 (Tropic.Op.subRow q3 q4 q4)
                                         have q9 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                         have q13 := fun (q11 : ¬Tropic.Good q3 true false q4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q11)
                                         have q18 := fun (q1 : @Not (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 1))) => have q16 := (fun (q10 : Tropic.Good q3 true true q5) => have q14 := (@Iff.mpr (@LE.le
                                           (NSA.Obj.El (fixed ℝ)) _ 1 1) (Tropic.Good q3 true true q5) (Tropic.Op.leSub q3 q4 q4) q10 :); have q15 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) _
                                           (Classical.byContradiction q13) q14 :); (q1 q15 :) :); (Tropic.Lin.finish q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q5) fun h => q4 }) true q5 true (Tropic.Pack.spot (Nat.pow 5 0))
                                                                                                     (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0))
                                                                                                     (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) q9 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q16 :)
                                         exact Classical.byContradiction q18)
                                      | (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                         have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                         have q7 := fun (q5 : ¬Tropic.Good q3 true false (Tropic.Step.one q3)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q5)
                                         have q8 := @And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 0) (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Tropic.Step.of_zero _ _ true q4) (Classical.byContradiction q7)
                                         have q9 := fun (q1 : @Not (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 0) (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1))) => q1 q8
                                         exact Classical.byContradiction q9))
  have trace : Z.tr = (X.cut t).dim := by
    unfold Z; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.tr (Obj.Flag.rescore (X.val w) (probe G t).run (probe G t).mono (probe G t).mod (probe G t).legal) = Obj.Sub.dim ((X.val w).cut t) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q1 := @id (∀ (w : NSA.Obj.El E.Ω), Obj.Flag.tr ((Ray.bend X (probe G t)).val w) = Obj.Sub.dim ((Ray.cut X t).val w)) q0
                  exact Stat.same (@Ray.stat_tr G κ C E (Ray.bend X (probe G t))) (@Cut.stat_dim G κ C E (Ray.cut X t)) q1)); intro a; 
                                (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @Eq (NSA.Obj.El (fixed ℝ)) ((probe G t).run x) (@ite (NSA.Obj.El (fixed ℝ)) (t ≤ x)
                                   (Classical.propDecidable (t ≤ x)) 1 0) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q1 := @Obj.Stage.Eval.x G κ C (E.V a) (X.val a) (X.val a) (Obj.stageOf (X.val a) (X.val a))
                                    have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (probe G t)) (@Curve.mod G (probe G t)) (@Curve.legal G (probe G t))
                                    have q3 := Obj.Stage.eq (Obj.Stage.Eval.tr q2) (Obj.Stage.Mark.dim (Obj.Stage.Eval.cut q1 t))
                                    exact Obj.Stage.finish _ q3 q0))
    intros; dsimp [probe]
  have lo : (d.Vane spare plus).tr ≤ G.res' (divisor.val*t) m + (d.Vane spare plus).pair Z := by
    change (divisor.on X).tr ≤ _ + (divisor.on X).pair Z
    unfold Z; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.tr (Obj.Flag.rescore (X.val w) (curve divisor G).run (curve divisor G).mono (curve divisor G).mod (curve divisor G).legal) ≤ Scale.res' G (divisor.val * t) m * Obj.dim
                 (E.V w) + Obj.Flag.pair (Obj.Flag.rescore (X.val w) (curve divisor G).run (curve divisor G).mono (curve divisor G).mod (curve divisor G).legal) (Obj.Flag.rescore (X.val w) (probe G t).run (probe G t).mono (probe G t).mod
                 (probe G t).legal) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  have q1 := @id (∀ (w : NSA.Obj.El E.Ω), Obj.Flag.tr ((on divisor X).val w) ≤ Scale.res' G (divisor.val * t) m * Obj.dim (E.V w) + Obj.Flag.pair ((on divisor X).val w) ((Ray.bend X (probe G t)).val w)) q0
                  exact Stat.le (@Ray.stat_tr G κ C E (on divisor X)) (@Stat.add G κ C E _ _ _ _ (@stat_const G κ C E _) (@Ray.stat_pair G κ C E _ _)) q1)); intro a; 
                                (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (curve divisor G).run x ≤ divisor.val * t * 1 + (curve divisor G).run x * (probe G t).run x from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1
                                    have q1 := @Obj.Stage.dim G κ C (E.V a) (X.val a) (X.val a) (Obj.stageOf (X.val a) (X.val a))
                                    have q2 := Obj.Stage.Val.mul_l q1 (Obj.Stage.scalar_rep _ m)
                                    have q3 := @Obj.Stage.Eval.x G κ C (E.V a) (X.val a) (X.val a) (Obj.stageOf (X.val a) (X.val a))
                                    have q4 := Obj.Stage.Eval.rescore q3 _ (@Curve.mono G (curve divisor G)) (@Curve.mod G (curve divisor G)) (@Curve.legal G (curve divisor G))
                                    have q5 := Obj.Stage.Eval.rescore q3 _ (@Curve.mono G (probe G t)) (@Curve.mod G (probe G t)) (@Curve.legal G (probe G t))
                                    have q6 := Obj.Stage.le (Obj.Stage.Eval.tr q4) (Obj.Stage.Val.add q2 (Obj.Stage.Eval.pair q4 q5))
                                    exact Obj.Stage.finish _ q6 q0))
    intro x; intros; change divisor.val*x ≤ divisor.val*t*1 + divisor.val*x*(if t ≤ x then 1 else 0)
    split <;> (first
               | (set_option backward.isDefEq.respectTransparency false in
                  let q2 := divisor.val
                  let q3 := q2 * x
                  let q4 := q2 * t
                  let q5 := q4 * 1 + q3 * 1
                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                  let q8 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                    (Tropic.X.NF.setup q7) t (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                  have q9 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) t (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
                  have q10 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q2 _ _ _ 1 q9
                  have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                  have q12 := Tropic.X.NF.mul q7 q2 t q4 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) t (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q7)))) q8 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 t) q11
                  let q13 := Tropic.Op.sub q7 q3 q5
                  let q14 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                    (Tropic.X.NF.setup q7) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                  have q15 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
                  have q16 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q2 _ _ _ 1 q15
                  have q17 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                  have q18 := Tropic.X.NF.mul q7 q2 x q3 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q7)))) q14 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 x) q17
                  have q19 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q8 q14
                  have q20 := Tropic.Op.scaleMul _ _ _ _ _ _ (@Tropic.Op.flipMul q7 q4 _ _ rfl) (Tropic.Op.oneRow q7)
                  have q21 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) t
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                  have q22 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 (@Eq.refl Bool true)
                  have q23 := Tropic.X.NF.scale q7 q4 (q4 * 1) q8 q8 0 1 0 0 (@Eq.refl Bool true) q20 q12 q22
                  have q24 := Tropic.Op.scaleMul _ _ _ _ _ _ (@Tropic.Op.flipMul q7 q3 _ _ rfl) (Tropic.Op.oneRow q7)
                  have q25 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) x
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                  have q26 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 (@Eq.refl Bool true)
                  have q27 := Tropic.X.NF.scale q7 q3 (q3 * 1) q14 q14 0 1 0 0 (@Eq.refl Bool true) q24 q18 q26
                  have q28 := Tropic.X.NF.add q7 (q4 * 1) (q3 * 1) q5 q8 q14 (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 q8) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5) q23 q27 q19
                  have q29 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14
                  have q30 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) t
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q31 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q30 q29
                  have q32 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q5) q18 q28 q31
                  have q33 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) t
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q34 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good q7 true q13 false q4 q8 q12 n) q32 q33
                  have q35 := @Iff.mpr _ (Tropic.Good q7 true true q13) (Tropic.Op.leSub q7 q3 q5) q34
                  exact Classical.byContradiction (fun (q1 : ¬q3 ≤ q5) => q1 q35))
               | (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  let q2 := divisor.val
                  let q3 := q2 * x
                  let q4 := q2 * t
                  let q5 := q4 * 1
                  let q6 := q5 + q3 * 0
                  have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                  have q9 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) t (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))
                  have q10 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q2 _ _ _ 1 q9
                  have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                  have q12 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))
                  have q13 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q2 _ _ _ 1 q12
                  have q14 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q13 rfl
                  let q15 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                    (Tropic.X.NF.setup q8) t (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                  have q16 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2
                    (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))))
                  have q17 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q11 q14 q16
                  let q18 := Tropic.Op.sub q8 t x
                  let q19 := Tropic.Op.mul q8 q2 q18
                  have q20 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))
                    (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q21 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) t
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                  have q22 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q20 q21
                  have q23 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 t x) (Tropic.X.NF.atom q8 t) (Tropic.X.NF.atom q8 x) q22
                  have q24 := Tropic.X.NF.mul _ q2 _ q19 _ _ _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q19) (Tropic.X.NF.atom q8 q2) q23 q17
                  have q27 := fun (q25 : ¬Tropic.Good q8 true false q18) => Iff.mp (Iff.refl (¬t ≤ x)) qi1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 t x) (@Tropic.Step.sign_cover q8 q18 q25))
                  have q28 := Tropic.Step.prod_sign _ q2 _ q19 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q19) false _ (And.left (cost (pool * dry))) (Classical.byContradiction q27)
                  let q29 := Tropic.Op.sub q8 q3 q6
                  have q30 := Tropic.Op.flipMul q8 q4 (Tropic.Step.one q8) q5 rfl
                  have q31 := Tropic.Op.scaleMul _ _ _ _ _ _ q30 (Tropic.Op.oneRow q8)
                  have q32 := Tropic.X.NF.mul q8 q2 t q4 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) t (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q8)))) q15 rfl (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 t) q11
                  have q33 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) t
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                  have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
                  have q35 := Tropic.X.NF.scale q8 q4 q5 q15 q15 0 1 0 0 (@Eq.refl Bool true) q31 q32 q34
                  have q36 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15
                  have q37 := Tropic.X.NF.add q8 q5 (q3 * 0) q6 q15 (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)) q15 rfl q35 (@Tropic.X.NF.scaleZero q8 q3 _ 0 (@Tropic.Op.scaleMul q8 _ q3 _ 1 0
                    (@Tropic.Op.flipMul q8 q3 _ _ rfl) (@Tropic.Op.zeroRow q8))) q36
                  have q38 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                  have q39 := Tropic.X.NF.mul q8 q2 x q3 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3) (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 x) q38
                  have q40 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) t
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q41 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2
                    (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))))
                  have q42 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q40 q41
                  have q43 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q3 q6) q39 q37 q42
                  have q44 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
                  have q45 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q46 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) t
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q47 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q45 q46 q44
                  have q48 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ _ q29 false _ _ q24 q28) q43 q47
                  have q49 := @Iff.mpr _ (Tropic.Good q8 true true q29) (Tropic.Op.leSub q8 q3 q6) q48
                  exact Classical.byContradiction (fun (q1 : ¬q3 ≤ q6) => q1 q49)))
  have hi : G.res' (divisor.val*t) m * Z.tr ≤ (d.Vane spare plus).pair Z := by
    change _ ≤ (divisor.on X).pair Z
    unfold Z; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Scale.res' G (divisor.val * t) m * Obj.Flag.tr (Obj.Flag.rescore (X.val w) (probe G t).run (probe G t).mono (probe G t).mod (probe G t).legal) ≤ Obj.Flag.pair (Obj.Flag.rescore (X.val w)
                 (curve divisor G).run (curve divisor G).mono (curve divisor G).mod (curve divisor G).legal) (Obj.Flag.rescore (X.val w) (probe G t).run (probe G t).mono (probe G t).mod (probe G t).legal) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  have q1 := Stat.mul (@Ray.stat_tr G κ C E (Ray.bend X (probe G t))) (Scale.res' G (divisor.val * t) m)
                  have q2 := @Ray.stat_pair G κ C E (on divisor X) (Ray.bend X (probe G t))
                  have q3 := @id (∀ (w : NSA.Obj.El E.Ω), Scale.res' G (divisor.val * t) m * Obj.Flag.tr ((Ray.bend X (probe G t)).val w) ≤ Obj.Flag.pair ((on divisor X).val w) ((Ray.bend X (probe G t)).val w)) q0
                  exact Stat.le q1 q2 q3)); intro a; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → divisor.val * t * (probe G t).run x ≤ (curve divisor G).run x * (probe G t).run x from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1
                                                         have q1 := @Obj.Stage.Eval.x G κ C (E.V a) (X.val a) (X.val a) (Obj.stageOf (X.val a) (X.val a))
                                                         have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (probe G t)) (@Curve.mod G (probe G t)) (@Curve.legal G (probe G t))
                                                         have q3 := Obj.Stage.Val.mul_l (Obj.Stage.Eval.tr q2) (Obj.Stage.scalar_rep _ m)
                                                         have q4 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve divisor G)) (@Curve.mod G (curve divisor G)) (@Curve.legal G (curve divisor G))
                                                         exact Obj.Stage.finish _ (Obj.Stage.le q3 (Obj.Stage.Eval.pair q4 q2)) q0))
    intro x; intros; change divisor.val*t*(if t ≤ x then 1 else 0) ≤ divisor.val*x*(if t ≤ x then 1 else 0)
    split <;> (first
               | (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  let q2 := divisor.val
                  let q3 := q2 * t
                  let q4 := q3 * 1
                  let q5 := q2 * x
                  let q6 := q5 * 1
                  have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                  have q9 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))
                  have q10 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q2 _ _ _ 1 q9
                  have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q10 rfl
                  have q12 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) t (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))
                  have q13 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q2 _ _ _ 1 q12
                  have q14 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                  let q15 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                    (Tropic.X.NF.setup q8) t (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                  have q16 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2
                    (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))) q15
                  have q17 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q11 q14 q16
                  have q18 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.mul q8 q2 (Tropic.Op.sub q8 t x))
                  have q19 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))
                    (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q20 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) t
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                  have q21 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q19 q20
                  have q22 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 t x) (Tropic.X.NF.atom q8 t) (Tropic.X.NF.atom q8 x) q21
                  have q23 := Tropic.X.NF.mul _ q2 _ (Tropic.Op.mul q8 q2 (Tropic.Op.sub q8 t x)) _ _ _ q18 (Tropic.X.NF.atom q8 q2) q22 q17
                  let q24 := Tropic.Op.sub q8 q4 q6
                  have q25 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 t x)) (Tropic.Op.leSub q8 t x) qi1
                  have q26 := Tropic.Step.prod_sign _ q2 _ (Tropic.Op.mul q8 q2 (Tropic.Op.sub q8 t x)) q18 false _ (And.left (cost (pool * dry))) q25
                  have q27 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
                  have q28 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) t
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q29 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q30 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q28 q29 q27
                  have q31 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 true _ _ q23 q26) q30
                  have q32 := Tropic.Op.flipMul q8 q3 (Tropic.Step.one q8) q4 rfl
                  have q33 := Tropic.Op.scaleMul _ _ _ _ _ _ q32 (Tropic.Op.oneRow q8)
                  have q34 := Tropic.X.NF.mul q8 q2 t q3 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) t (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q8)))) q15 rfl (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 t) q14
                  have q35 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) t
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                  have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 (@Eq.refl Bool true)
                  have q37 := Tropic.X.NF.scale q8 q3 q4 q15 q15 0 1 0 0 (@Eq.refl Bool true) q33 q34 q36
                  have q38 := Tropic.Op.flipMul q8 q5 (Tropic.Step.one q8) q6 rfl
                  have q39 := Tropic.Op.scaleMul _ _ _ _ _ _ q38 (Tropic.Op.oneRow q8)
                  let q40 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                    (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                  have q41 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                  have q42 := Tropic.X.NF.mul q8 q2 x q5 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                    (fixed ℝ)) (Tropic.X.NF.setup q8)))) q40 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5) (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 x) q41
                  have q43 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                  have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 (@Eq.refl Bool true)
                  have q45 := Tropic.X.NF.scale q8 q5 q6 q40 q40 0 1 0 0 (@Eq.refl Bool true) q39 q42 q44
                  have q46 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15
                  have q47 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q29 q46
                  have q48 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q6) q37 q45 q47
                  have q49 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) t
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q50 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) x
                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q49 q50 q27
                  have q52 := @Iff.mpr _ (Tropic.Good q8 true true q24) (Tropic.Op.leSub q8 q4 q6) (Tropic.X.D.doneNeg _ _ _ _ _ q31 q48 q51)
                  exact Classical.byContradiction (fun (q1 : ¬q4 ≤ q6) => q1 q52))
               | (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                  have q4 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)
                    (hnatCast N) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                  have q5 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hnatCast N) (hnatCast N)) (Tropic.X.NF.atom q3 (hnatCast N)) (Tropic.X.NF.atom q3 (hnatCast N)) q4
                  have q6 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (hnatCast N) (hnatCast N))) (Tropic.Op.eqSub q3 (hnatCast N) (hnatCast N)) rfl
                  have q7 := Tropic.X.D.good _ _ (Tropic.Step.zero q3) _ _ _ q5 (Tropic.Step.of_zero _ _ true q6)
                  have q8 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))
                  have q9 := Tropic.X.D.doneNeg _ _ _ _ (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) (Tropic.X.D.negate _ _ _ _ _ q7 q8) rfl q8
                  let q10 := Tropic.Op.sub q3 (divisor.val * t * 0) (divisor.val * x * 0)
                  have q11 := Tropic.X.D.good _ _ q10 _ _ (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) rfl q9
                  have q12 := Tropic.Op.subRow q3 (divisor.val * t * 0) (divisor.val * x * 0)
                  have q13 := Tropic.X.NF.scaleZero q3 (divisor.val * t) (divisor.val * t * 0) 0 (@Tropic.Op.scaleMul q3 _ _ _ 1 0 (@Tropic.Op.flipMul q3 _ _ _ rfl) (@Tropic.Op.zeroRow q3))
                  have q14 := Tropic.X.NF.scaleZero q3 (divisor.val * x) (divisor.val * x * 0) 0 (@Tropic.Op.scaleMul q3 _ _ _ 1 0 (@Tropic.Op.flipMul q3 _ _ _ rfl) (@Tropic.Op.zeroRow q3))
                  have q15 := Tropic.X.NF.sub _ _ _ _ (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) _ q12 q13 q14 q8
                  have q16 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q11 q8) q15 q8
                  have q17 := Tropic.Op.leSub q3 (divisor.val * t * 0) (divisor.val * x * 0)
                  have q18 := @Iff.mpr _ (Tropic.Good q3 true true q10) q17 q16
                  have q19 := fun (q1 : ¬divisor.val * t * 0 ≤ divisor.val * x * 0) => q1 q18
                  exact Classical.byContradiction q19))
  rw [←show Z.tr = ((d.raw plus).cut t).dim from trace]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.res G (Q 1000)⁻¹
   have q4 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 510000000 rfl
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Q 501000000
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 510000000) (Tropic.Step.one q6)) (@Iff.refl _) (Q_gap q4)
   have q9 := Tropic.Step.cmp_link q6 (Scale.v G) (Q 510000000) (Tropic.Step.one q6) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
   have q10 := Tropic.spot_intro q6 (({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => warm ^ 2) (Tropic.fork q6 3 (fun h => q7) fun h =>
     Tropic.Step.cost q6 q7)) } : (Tropic.Basis q6)) :) 0 (Tropic.Step.one q6) 13 rfl rfl
   have q11 := Tropic.spot_intro q6 (({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => warm ^ 2) (Tropic.fork q6 3 (fun h => q7) fun h =>
     Tropic.Step.cost q6 q7)) } : (Tropic.Basis q6)) :) 1 (Q 510000000) 13 rfl rfl
   have q12 := Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q10 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ q7 _ (@Tropic.Mag.rootMark q6 _))
   have q13 := Tropic.checked q6 (({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => warm ^ 2) (Tropic.fork q6 3 (fun h => q7) fun h =>
     Tropic.Step.cost q6 q7)) } : (Tropic.Basis q6)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
   have q14 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q8 q9 _ q12 q13
   have q17 := fun (q15 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q15)
   have q18 := Tropic.spot_intro q6 (({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => warm ^ 2) (Tropic.fork q6 3 (fun h => q7) fun h =>
     Tropic.Step.cost q6 q7)) } : (Tropic.Basis q6)) :) 3 q7 13 rfl rfl
   have q19 := Tropic.spot_intro q6 (({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => warm ^ 2) (Tropic.fork q6 3 (fun h => q7) fun h =>
     Tropic.Step.cost q6 q7)) } : (Tropic.Basis q6)) :) 2 (warm ^ 2 :) 13 rfl rfl
   have q20 := Tropic.Mag.ofPow _ _ _ _ q18 _ _ q19 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (warm ^ 2 :)) q17
   have q21 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 q7 (Scale.v G)) _ q20
   have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q10)) _ q21
   have q23 := Tropic.spot_intro q6 (({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => warm ^ 2) (Tropic.fork q6 3 (fun h => q7) fun h =>
     Tropic.Step.cost q6 q7)) } : (Tropic.Basis q6)) :) 4 (Tropic.Step.cost q6 q7) 13 rfl rfl
   have q24 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q7 (Scale.v G))
   have q25 := Tropic.Mag.marked _ _ _ _ _ q23 (Tropic.Mag.leftMark _ _ _ _ q24)
   have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 2) _ (@Tropic.Mag.times q6 _ _ _ (@Tropic.Mag.weak q6 _ _ _ q7 _ q18 _ _ q23 (@Tropic.Step.cost_lb q6 q7) q17 (@Tropic.Mag.twoMark q6 _)) 2)
   have q29 := fun (q3 : (¬Scale.Mod G (warm ^ 2) :)) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q6 _ 2 _ 13 rfl rfl) q3 q9 _ (Tropic.Mag.plus _ _ _ _ q22 _ q26) (@Tropic.checked q6 _ _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q14 q27) :)
   have q30 := Classical.byContradiction q29
   let q31 := Scale.res' G (warm ^ 2) q30 * Ray.tr Z
   let q32 := Scale.res' G (divisor.val * t) m + q31
   let q33 := Scale.res' G (divisor.val * t) m * Ray.tr Z
   have q35 := @Scale.instIsStrictOrderedRingR G
   let q36 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q35 }
   let q37 := Tropic.Step.two q36
   let q38 := q33 - q31
   let q39 := max q38 0
   let q40 := Tropic.Step.zero q36
   let q41 := Tropic.Op.sub q36 q39 q40
   let q43 := max (Ray.pair (Vane d spare plus) Z - q31) 0
   let q44 := q2 - q32
   let q45 := max q44 0
   let q46 := Tropic.Op.sub q36 q45 q40
   let q47 := Tropic.Step.one q36
   let q48 : (Tropic.Basis q36) := { base := 35, env := Tropic.fork q36 11 (Tropic.fork q36 5 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => q41) (Tropic.fork q36 1 (fun h => q40) fun h => q39)) (Tropic.fork q36 3 (fun h => q46)
                                       (Tropic.fork q36 4 (fun h => q45) fun h => Scale.res G (divisor.val * t)))) (Tropic.fork q36 8 (Tropic.fork q36 6 (fun h => q31) (Tropic.fork q36 7 (fun h => q32) fun h => q44)) (Tropic.fork q36 9
                                       (fun h => q2) (Tropic.fork q36 10 (fun h => Tropic.Op.sub q36 q45 q44) fun h => Ray.pair (Vane d spare plus) Z)))) (Tropic.fork q36 17 (Tropic.fork q36 14 (Tropic.fork q36 12 (fun h => Scale.res' G
     (divisor.val * t) m + Ray.pair (Vane d spare plus) Z) (Tropic.fork q36 13 (fun h => Tropic.Op.sub q36 (Ray.tr (Vane d spare plus)) (Scale.res' G (divisor.val * t) m + Ray.pair (Vane d spare plus) Z)) fun h => Ray.tr
     (Vane d spare plus))) (Tropic.fork q36 15 (fun h => Tropic.Op.sub q36 q2 (Ray.tr (Vane d spare plus))) (Tropic.fork q36 16 (fun h => Ray.pair (Vane d spare plus) Z - q31) fun h => Tropic.Op.sub q36 q43 (Ray.pair
     (Vane d spare plus) Z - q31)))) (Tropic.fork q36 20 (Tropic.fork q36 18 (fun h => q43) (Tropic.fork q36 19 (fun h => q47) fun h => q38)) (Tropic.fork q36 21 (fun h => q33) (Tropic.fork q36 22 (fun h => Tropic.Op.sub q36 q39 q38)
     fun h => Tropic.Op.sub q36 q33 (Ray.pair (Vane d spare plus) Z))))) }
   have q49 := Tropic.spot_intro q36 q48 22 (Tropic.Op.sub q36 q39 q38) 35 rfl rfl
   have q50 := Tropic.Lin.radd _ _ _ _ q49 _ _ (Tropic.spot_intro q36 q48 20 q38 35 rfl rfl) _ _ (Tropic.spot_intro q36 q48 2 q39 35 rfl rfl) (Tropic.Op.subRow q36 q39 q38)
   have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q36 q48 0 q41 35 rfl rfl) _ _ (Tropic.spot_intro q36 q48 1 q40 35 rfl rfl) _ _ (Tropic.spot_intro q36 q48 2 q39 35 rfl rfl) (Tropic.Op.subRow q36 q39 q40)
   have q52 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.rzNeg _ _ _ q51)
   have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q36 _ _ (@Tropic.Lin.radd q36 _ q38 _ (@Tropic.spot_intro q36 _ 20 q38 35 rfl rfl) q31 _ (@Tropic.spot_intro q36 _ 6 q31 35 rfl rfl) q33 _
     (@Tropic.spot_intro q36 _ 21 q33 35 rfl rfl) (@Tropic.Op.subRow q36 q33 q31))) _ q52
   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q36 q48 _ _ (@Tropic.spot_intro q36 q48 16 _ 35 rfl rfl) q31 _ (@Tropic.spot_intro q36 q48 6 q31 35 rfl rfl) _ _ (@Tropic.spot_intro q36 q48 11 _ 35 rfl rfl)
     (@Tropic.Op.subRow q36 _ q31)) _ (@Tropic.Lin.rzNeg q36 q48 _ (@Tropic.Lin.radd q36 q48 _ _ (@Tropic.spot_intro q36 q48 17 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q36 q48 16 _ 35 rfl rfl) q43 _
     (@Tropic.spot_intro q36 q48 18 q43 35 rfl rfl) (@Tropic.Op.subRow q36 q43 _)))
   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q36 q48 _ _ (@Tropic.spot_intro q36 q48 23 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q36 q48 11 _ 35 rfl rfl) q33 _ (@Tropic.spot_intro q36 q48 21 q33 35 rfl rfl)
     (@Tropic.Op.subRow q36 q33 _)) _ q54
   have q56 := Tropic.Lin.ofZero _ _ true q41 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q55)
   have q57 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q40)
   have q58 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (Tropic.spot_intro q36 q48 1 q40 35 rfl rfl) q57
   let q61 := Scale.res G (Q 500000000)
   have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q36 q48 _ (@Tropic.Lin.radd q36 q48 _ _ (@Tropic.spot_intro q36 q48 5 _ 35 rfl rfl) q31 _ (@Tropic.spot_intro q36 q48 6 q31 35 rfl rfl) q32 _
     (@Tropic.spot_intro q36 q48 7 q32 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q36 q48 _ (@Tropic.Lin.radd q36 q48 q44 _ (@Tropic.spot_intro q36 q48 8 q44 35 rfl rfl) q32 _ (@Tropic.spot_intro q36 q48 7 q32 35 rfl rfl) q2 _
     (@Tropic.spot_intro q36 q48 9 q2 35 rfl rfl) (@Tropic.Op.subRow q36 q2 q32)))
   have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q36 q48 _ _ (@Tropic.spot_intro q36 q48 10 _ 35 rfl rfl) q44 _ (@Tropic.spot_intro q36 q48 8 q44 35 rfl rfl) q45 _ (@Tropic.spot_intro q36 q48 4 q45 35 rfl rfl)
     (@Tropic.Op.subRow q36 q45 q44)) _ (@Tropic.Lin.rzNeg q36 q48 _ (@Tropic.Lin.radd q36 q48 q46 _ (Tropic.spot_intro q36 q48 3 q46 35 rfl rfl) q40 _ (Tropic.spot_intro q36 q48 1 q40 35 rfl rfl) q45 _
     (@Tropic.spot_intro q36 q48 4 q45 35 rfl rfl) (@Tropic.Op.subRow q36 q45 q40)))
   have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q36 q48 _ (@Tropic.Lin.radd q36 q48 _ _ (@Tropic.spot_intro q36 q48 5 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q36 q48 11 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro q36 q48 12 _ 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q36 q48 _ _ (@Tropic.spot_intro q36 q48 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q36 q48 12 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q36 q48 14 _ 35 rfl rfl)
     (@Tropic.Op.subRow q36 _ _))) _ (@Tropic.Lin.rzPlus q36 q48 _ (@Tropic.Lin.radd q36 q48 _ _ (@Tropic.spot_intro q36 q48 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q36 q48 14 _ 35 rfl rfl) q2 _ (@Tropic.spot_intro q36 q48 9 q2 35 rfl rfl)
     (@Tropic.Op.subRow q36 q2 _)) _ q54)
   have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q64 _ q65) _ q66
   have q68 := Tropic.Lin.ofGood _ _ _ q46 _ _ _ (Tropic.spot_intro q36 q48 1 q40 35 rfl rfl) q57
   have q71 := Tropic.Lin.ofZero _ _ false q45 _ (@Tropic.Lin.rzNeg q36 q48 _ (@Tropic.Lin.radd q36 q48 q46 _ (Tropic.spot_intro q36 q48 3 q46 35 rfl rfl) q40 _ (Tropic.spot_intro q36 q48 1 q40 35 rfl rfl) q45 _
     (Tropic.spot_intro q36 q48 4 q45 35 rfl rfl) (@Tropic.Op.subRow q36 q45 q40)))
   have q72 := Tropic.Lin.ofGood _ _ false q45 false _ _ (Tropic.spot_intro q36 q48 1 q40 35 rfl rfl) rfl
   have q75 := @Iff.mp _ (¬Tropic.Cmp q36 q61 q47 q43) (@Iff.refl _) (@upper _ qi1 _ _ _ _ h p _ cal z)
   have q85 := Tropic.spot_intro q36 q48 13 (Tropic.Op.sub q36 (Ray.tr (Vane d spare plus)) (Scale.res' G (divisor.val * t) m + Ray.pair (Vane d spare plus) Z)) 35 rfl rfl
   have q86 := @Iff.mp _ (Tropic.Good q36 true true (Tropic.Op.sub q36 (Ray.tr (Vane d spare plus)) (Scale.res' G (divisor.val * t) m + Ray.pair (Vane d spare plus) Z))) (@Tropic.Op.leSub q36 _ _) lo
   have q87 := Tropic.spot_intro q36 q48 15 (Tropic.Op.sub q36 q2 (Ray.tr (Vane d spare plus))) 35 rfl rfl
   have q88 := Tropic.Op.leSub q36 q2 (Ray.tr (Vane d spare plus))
   have q89 := @_root_.OAI.NumberTheory.RankCircuits.XTR.Player.Deck.First.trace _ qi1 _ _ _ _ h p
   have q90 := @Iff.mp _ (Tropic.Good q36 true true (Tropic.Op.sub q36 q2 (Ray.tr (Vane d spare plus)))) q88 q89
   have q91 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Lin.ofGood _ _ _ q46 _ _ _ q85 q86) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Lin.ofGood _ _ _ q46 _ _ _ q87 q90)
   have q93 := Tropic.Lin.ofGood _ _ true q46 false _ _ (@Tropic.spot_intro q36 q48 17 _ 35 rfl rfl) (@Tropic.Op.maxX q36 _ q40)
   have q107 := fun (q62 : Tropic.Cmp q36 q61 q47 q45) => have q76 := (Tropic.Step.cmp_link _ _ _ _ q62 (Tropic.Step.cmp_z _ _ _ _ q75) :); have q78 := (fun (q70 : ¬Tropic.Cmp q36 q37 q45 q46) =>
     have q73 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q36 q48 3 q46 35 rfl rfl) q70 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 1)) q72 (Tropic.Pack.spot (Nat.pow 35 3)) q73 :);
     (Tropic.Lin.finish q36 q48 false q45 false (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q36 q48 4 q45 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
     (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q74) 0
     (@Tropic.checked q36 q48 _ 35 rfl rfl) q76 :) :); have q80 := (fun (q69 : ¬Tropic.Good q36 false false (Tropic.Op.sub q36 q45 q44)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q76
     (Tropic.Op.maxComp q36 q44 q40 q69) :); have q81 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q80) :); have q82 := (Tropic.Lin.ofGood _ _ _ q46 _ _ _ (@Tropic.spot_intro q36 q48 10 _ 35 rfl rfl) q81 :);
     have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 1)) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q46 _ q67) _ q83 :);
     have q99 := (fun (q96 : Tropic.Good q36 true true q46) => have q97 := (Tropic.Step.sign_zero _ q46 (Tropic.Op.maxY q36 q44 q40) q96 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q76 q97 :) :); have q101 := (fun
     (q63 : ¬Tropic.Promo q36 true q46 q43) => have q92 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q36 q48 18 q43 35 rfl rfl) q63 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 18))) q92 (Tropic.Pack.spot (Nat.pow 35 17)) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ q84 _ (Tropic.Lin.plus _ _ _ _ _ q91 _ q94) :); (Tropic.Lin.finish q36 q48 true q46 true (Tropic.Pack.spot (Nat.pow 35 3))
     (Tropic.spot_intro q36 q48 3 q46 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5))
     (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 18))) (Tropic.Pack.spot (Nat.pow 35 17))))) q95 0 (@Tropic.checked q36 q48 _ 35 rfl rfl) q99 :) :); have q102 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q101) :); have q103 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q78) q76 :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q36 q48 19 q47 35 rfl rfl) _ _ (Tropic.spot_intro q36 q48 4 q45 35 rfl rfl) q62 (Tropic.Step.cmp_z _ _ _ _ q75)
     (Tropic.Mag.rootMark q36 q61) :); have q105 := (Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.plus q36 q48 q61 _ (@Tropic.Mag.weak q36 q48 q61 q37 q45 _ (Tropic.spot_intro q36 q48 4 q45 35 rfl rfl) q46 _
     (Tropic.spot_intro q36 q48 3 q46 35 rfl rfl) (Classical.byContradiction q78) q76 (@Tropic.Mag.twoMark q36 q61)) _ (@Tropic.Mag.weak q36 q48 q61 q37 q46 _ (Tropic.spot_intro q36 q48 3 q46 35 rfl rfl) q43 _
     (Tropic.spot_intro q36 q48 18 q43 35 rfl rfl) q102 q103 (@Tropic.Mag.twoMark q36 q61))) :); have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q36 q48 18 q43 35 rfl rfl) _ _ (Tropic.spot_intro q36 q48 19 q47 35 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@upper G qi1 κ C E d h p Z cal z)) (Tropic.Step.cmp_link _ q37 _ _ q102 q103) _ q105 (@Tropic.checked q36 q48 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q106 :)
   have q108 := @Iff.mpr _ (¬Tropic.Cmp q36 q61 q47 q45) (Iff.refl (¬Grow (wGoal G) 1 q45)) q107
   have q117 := Tropic.Lin.ofGood _ _ true q41 false _ _ (@Tropic.spot_intro q36 q48 17 _ 35 rfl rfl) (@Tropic.Op.maxX q36 _ q40)
   have q119 := Tropic.spot_intro q36 q48 23 (Tropic.Op.sub q36 q33 (Ray.pair (Vane d spare plus) Z)) 35 rfl rfl
   have q120 := Tropic.Op.leSub q36 q33 (Ray.pair (Vane d spare plus) Z)
   have q121 := @Iff.mp _ (Tropic.Good q36 true true (Tropic.Op.sub q36 q33 (Ray.pair (Vane d spare plus) Z))) q120 hi
   have q133 := Tropic.checked q36 q48 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))))) 35 rfl rfl
   have q137 := Tropic.Lin.ofGood _ _ false q39 true _ _ (Tropic.spot_intro q36 q48 1 q40 35 rfl rfl) rfl
   have q139 := Tropic.Lin.ofZero _ _ false q39 _ q51
   have q141 := fun (q1 : ¬(AlmostLE (wGoal G) q2 q32 ∧ AlmostLE (wGoal G) q33 q31)) => have q110 := (fun (q60 : ¬Tropic.Cmp q36 q61 q47 q39) => have q109 := (@And.intro (AlmostLE (wGoal G) q2 q32) (AlmostLE (wGoal G) q33 q31) q108
     (@Iff.mpr _ _ (@Iff.refl _) q60) :); (q1 q109 :) :); have q111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) (Tropic.Step.cmp_z _ _ _ _ q75) :); have q131 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q36 q48 19 q47 35 rfl rfl) _ _ (Tropic.spot_intro q36 q48 2 q39 35 rfl rfl) (Classical.byContradiction q110) (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.rootMark q36 q61) :); have q135 := (fun
     (q34 : Tropic.Cmp q36 q37 q39 q41) => have q113 := (fun (q59 : ¬Tropic.Good q36 false false (Tropic.Op.sub q36 q39 q38)) => Tropic.Step.cmp_link _ _ _ _ q34 q111 (Tropic.Op.maxComp q36 q38 q40 q59) :);
     have q114 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q113) :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 1)) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22)))
     (Tropic.Lin.ofGood _ _ _ q41 _ _ _ q49 q114) :); have q126 := (fun (q124 : Tropic.Good q36 true true q41) => have q125 := (Tropic.Step.sign_zero _ q41 (Tropic.Op.maxY q36 q38 q40) q124 :);
     (Tropic.Step.cmp_link _ _ _ _ q34 q111 q125 :) :); have q128 := (fun (q42 : ¬Tropic.Promo q36 true q41 q43) => have q116 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q36 q48 18 q43 35 rfl rfl) q42 :);
     have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) q116 (Tropic.Pack.spot (Nat.pow 35 17)) q117 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23)))
     (Tropic.Lin.ofGood _ _ _ q41 _ _ _ q119 q121) _ q118 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q56 _ q115) _ q122 :); (Tropic.Lin.finish q36 q48 true q41 true (Tropic.Pack.spot (Nat.pow 35 0))
     (@Tropic.spot_intro q36 _ 0 q41 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot
     (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16))
     (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 18)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.spot (Nat.pow 35 17))))) q123 0 (@Tropic.checked q36 q48 _ 35 rfl rfl) q126 :) :); have q129 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q128) :); have q130 := (Tropic.Step.cmp_link _ q37 _ _ q129 (Tropic.Step.cmp_link _ _ _ _ q34 q111) :); have q132 := (Tropic.Mag.plus _ _ _ _ q131 _ (@Tropic.Mag.plus q36 q48 q61 _
     (@Tropic.Mag.weak q36 q48 q61 q37 q39 _ (Tropic.spot_intro q36 q48 2 q39 35 rfl rfl) q41 _ (Tropic.spot_intro q36 q48 0 q41 35 rfl rfl) q34 q111 (@Tropic.Mag.twoMark q36 q61)) _ (@Tropic.Mag.weak q36 q48 q61 q37 q41 _
     (Tropic.spot_intro q36 q48 0 q41 35 rfl rfl) q43 _ (Tropic.spot_intro q36 q48 18 q43 35 rfl rfl) q129 (Tropic.Step.cmp_link _ _ _ _ q34 q111) (@Tropic.Mag.twoMark q36 q61))) :); have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q36 q48 18 q43 35 rfl rfl) _ _ (Tropic.spot_intro q36 q48 19 q47 35 rfl rfl) q75 q130 _ q132 q133 :); (Tropic.Mag.finish _ _ q134 :) :); have q136 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q36 q48 0 q41 35 rfl rfl) q135 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q137 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q136 :);
     (Tropic.Lin.finish q36 q48 false q39 true (Tropic.Pack.spot (Nat.pow 35 2)) (@Tropic.spot_intro _ _ 2 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot
        (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))))
        (Tropic.Lin.plus _ _ _ _ _ q139 _ q138) 0 (@Tropic.checked q36 q48 _ 35 rfl rfl) q111 :)
   exact Classical.byContradiction q141)

set_option maxHeartbeats 4000000 in
/-- Mass between a low and high threshold. -/
theorem First.drop (h : d.First) (p : d.Plays)
    (a b : ℝˢ) (al : 0 ≤ divisor.val*a)
    (au : divisor.val*a ≤ 2*(Q 2000)⁻¹)
    (bl : catchMax ≤ divisor.val*b)
    (bu : divisor.val*b ≤ 3*catchMax) :
    G.res catchMax⁻¹ < ((d.raw plus).cut a).dim - ((d.raw plus).cut b).dim := by
  have l := (h.inspect p a al (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := divisor.val * a
                                   have q3 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                   let q6 := Tropic.Step.one q5
                                   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 507000000) (Q 509000000) q6) (@Iff.refl _) (Q_gap q3)
                                   have q8 := Tropic.Step.cmp_link q5 (Scale.v polish) (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                   let q9 := Q 2000
                                   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q9)) (Tropic.fork q5 3 (fun h => q9⁻¹) (Tropic.fork q5 4
                                     (fun h => 2 * q9⁻¹) fun h => Tropic.Op.sub q5 q2 (2 * q9⁻¹))) }) 0 q6 11 rfl rfl
                                   have q12 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q11)
                                   have q14 := Tropic.Step.inv_good q5 q9 (q9⁻¹) rfl false false
                                   have q18 := fun (q13 : Tropic.Good q5 false false q9) => have q15 := (Tropic.Step.of_zero q5 (q9⁻¹) true (Iff.mpr q14 q13) :); have q16 := (Iff.mp (Tropic.Step.inv_good q5 q9 (q9⁻¹) rfl true true) q15 :);
                                     (@Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q9) (@And.left _ _ (@Q_large _)) q16 :)
                                   have q19 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q9)) (Tropic.fork q5 3 (fun h => q9⁻¹) (Tropic.fork q5 4
                                     (fun h => 2 * q9⁻¹) fun h => Tropic.Op.sub q5 q2 (2 * q9⁻¹))) }) 2 q9 11 rfl rfl
                                   have q20 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q9)) (Tropic.fork q5 3 (fun h => q9⁻¹) (Tropic.fork q5 4
                                     (fun h => 2 * q9⁻¹) fun h => Tropic.Op.sub q5 q2 (2 * q9⁻¹))) }) 3 (q9⁻¹) 11 rfl rfl
                                   have q21 := Tropic.Mag.ofInv _ _ _ _ q19 _ _ q20 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q9⁻¹)) q18
                                   have q22 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q21)
                                   have q23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q12 2) _ q22
                                   have q24 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q11 _ _ q19 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q8
                                   have q26 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) _ _ q20 1 2 (@Tropic.Op.scaleMul q5 _ _ _ 1 2 rfl (@Tropic.Op.castRow q5 2)))
                                   have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl)
                                     (@Tropic.Op.subRow q5 q2 _))
                                   have q29 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q9)) (Tropic.fork q5 3 (fun h => q9⁻¹) (Tropic.fork q5 4
                                     (fun h => 2 * q9⁻¹) fun h => Tropic.Op.sub q5 q2 (2 * q9⁻¹))) }) 5 (Tropic.Op.sub q5 q2 (2 * q9⁻¹)) 11 rfl rfl
                                   have q30 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (2 * q9⁻¹))) (Tropic.Op.leSub q5 q2 (2 * q9⁻¹)) au
                                   have q40 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q9)) (Tropic.fork q5 3 (fun h => q9⁻¹) (Tropic.fork q5 4
                                     (fun h => 2 * q9⁻¹) fun h => Tropic.Op.sub q5 q2 (2 * q9⁻¹))) }) 1 q2 11 rfl rfl
                                   have q41 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q9)) (Tropic.fork q5 3 (fun h => q9⁻¹) (Tropic.fork q5 4
                                     (fun h => 2 * q9⁻¹) fun h => Tropic.Op.sub q5 q2 (2 * q9⁻¹))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                   have q43 := fun (q1 : ¬Scale.Mod G q2) => have q35 := (fun (q33 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 (Tropic.Step.sign_zero q5 q2 al q33) :); have q37 := (fun
                                     (q25 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q9⁻¹) => have q28 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q25) 2 :);
                                     have q31 := (Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q30) :); have q32 := (Tropic.Lin.plus _ _ _ _ _
                                     (Tropic.Lin.ofZero _ _ true q2 _ q27) _ q31 :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q9))
                                                                                                                (Tropic.fork q5 3 (fun h => q9⁻¹) (Tropic.fork q5 4 (fun h => 2 * q9⁻¹) fun h => Tropic.Op.sub q5 q2
                                     (2 * q9⁻¹))) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
                                     (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 11 5))))) q32 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q35 :) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q20 (Classical.byContradiction q37)
                                     (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q39 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q24 _ q38) :);
                                     have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q40 q1 q8 _ q39 q41 :); (Tropic.Mag.finish _ _ q42 :)
                                   exact Classical.byContradiction q43))).1
  have u := (h.inspect p b (by (set_option backward.isDefEq.respectTransparency false in
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                let q5 := Q 502000000
                                have q7 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                  (Tropic.Step.sign_cover _ _ q2)
                                have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q5 (divisor.val * b)) (Tropic.fork q4 1 (fun h => divisor.val * b) fun h => q5) }) 2 q5 7 rfl rfl
                                have q9 := Tropic.Lin.ofGood _ _ _ (divisor.val * b) _ _ _ q8 (Classical.byContradiction q7)
                                have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q5 (divisor.val * b)) (Tropic.fork q4 1 (fun h => divisor.val * b) fun h => q5) }) 0 (Tropic.Op.sub q4 q5
                                  (divisor.val * b)) 7 rfl rfl
                                have q11 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (divisor.val * b))) (Tropic.Op.leSub q4 q5 (divisor.val * b)) bl
                                have q12 := Tropic.Lin.ofGood _ _ _ (divisor.val * b) _ _ _ q10 q11
                                have q13 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q12
                                have q14 := Tropic.Lin.ofZero _ _ true (divisor.val * b) _ (@Tropic.Lin.radd q4 _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) q5 _ q8 (@Tropic.Op.subRow q4 q5 _))
                                have q16 := fun (q1 : ¬0 ≤ divisor.val * b) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q13) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q1
                                exact Classical.byContradiction q16)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                           rename_i qi1
                                                                           let q2 := divisor.val * b
                                                                           have q3 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                           let q6 := Tropic.Step.one q5
                                                                           have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 507000000) (Q 509000000) q6) (@Iff.refl _) (Q_gap q3)
                                                                           have q8 := Tropic.Step.cmp_link q5 (Scale.v polish) (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                           have q9 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v G) (Q 502000000)) (Q 506000000))
                                                                             (Q 507000000)) (Q 509000000))
                                                                           have q10 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                                                                           have q11 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                                                           have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                           let q13 := Tropic.Op.sub q5 q2 (3 * catchMax)
                                                                           let q14 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h =>
                                                                                                              Tropic.Step.cost q5 (Q 502000000))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Q 502000000) fun h => q13) (Tropic.fork q5 5
                                                                                                              (fun h => Q 506000000) fun h => Tropic.Step.cost q5 (Q 506000000)))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Q 507000000)
                                                                             (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 (Q 507000000)) fun h => Q 509000000)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5
                                                                             (Q 509000000)) fun h => Q 510000000) (Tropic.fork q5 12 (fun h => 3 * catchMax) fun h => Tropic.Op.sub q5 (Q 502000000) q2))) }
                                                                           have q15 := Tropic.spot_intro q5 q14 2 (Tropic.Step.cost q5 (Q 502000000)) 15 rfl rfl
                                                                           have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 15 rfl rfl))) _
                                                                             (Tropic.Mag.marked _ _ _ _ _ q15 q11)
                                                                           have q17 := Tropic.spot_intro q5 q14 3 (Q 502000000) 15 rfl rfl
                                                                           have q18 := @Nat.le_of_ble_eq_true (Nat.succ 2000) 502000000 rfl
                                                                           have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 2000) (Q 502000000) q6) (@Iff.refl _) (Q_gap q18)
                                                                           let q20 := Tropic.Step.two q5
                                                                           have q21 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v G) (Q 502000000)) (Q 506000000))
                                                                             (Q 507000000)) (Q 509000000))
                                                                           have q22 := Tropic.Mag.weak _ _ _ q20 _ _ q17 _ _ q15 (Tropic.Step.cost_lb q5 (Q 502000000)) (Tropic.Step.cmp_z _ _ _ _ q19) q21
                                                                           have q24 := Tropic.spot_intro q5 q14 12 (3 * catchMax) 15 rfl rfl
                                                                           have q25 := Tropic.Op.scaleMul q5 3 (Q 502000000) (3 * catchMax) 1 3 rfl (Tropic.Op.castRow q5 3)
                                                                           have q26 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q24 _ _ q17 _ _ q25)
                                                                           have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 4 q13 15 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2
                                                                             (3 * catchMax))
                                                                           have q28 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
                                                                           have q32 := Tropic.spot_intro q5 q14 5 (Q 506000000) 15 rfl rfl
                                                                           have q33 := @Nat.le_of_ble_eq_true (Nat.succ 502000000) 506000000 rfl
                                                                           have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 502000000) (Q 506000000) q6) (@Iff.refl _) (Q_gap q33)
                                                                           have q35 := Tropic.Mag.weak _ _ _ q20 _ _ q32 _ _ (@Tropic.spot_intro q5 q14 6 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 (Q 506000000))
                                                                             (Tropic.Step.cmp_z _ _ _ _ q34) q21
                                                                           have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q14 _ _ _ (@Tropic.spot_intro q5 q14 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q10)) _ q35
                                                                           have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q14 _ _ (@Tropic.Mag.ofOne q5 q14 _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl))) _ q36
                                                                           have q38 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
                                                                           have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) _ _ q32 q34 q8 _ q37 q38
                                                                           have q40 := Tropic.spot_intro q5 q14 7 (Q 507000000) 15 rfl rfl
                                                                           have q41 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 507000000 rfl
                                                                           have q42 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 506000000) (Q 507000000) q6) (@Iff.refl _) (Q_gap q41)
                                                                           have q43 := Tropic.Mag.weak _ _ _ q20 _ _ q40 _ _ (@Tropic.spot_intro q5 q14 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 (Q 507000000))
                                                                             (Tropic.Step.cmp_z _ _ _ _ q42) q21
                                                                           have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q14 _ _ _ (@Tropic.spot_intro q5 q14 8 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _
                                                                             (Tropic.Mag.leftMark _ _ _ _ q9))) _ q43
                                                                           have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q14 _ _ (@Tropic.Mag.ofOne q5 q14 _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl))) _ q44
                                                                           have q46 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))) 15 rfl rfl
                                                                           have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) _ _ q40 q42 q8 _ q45 q46
                                                                           have q49 := Tropic.spot_intro q5 q14 9 (Q 509000000) 15 rfl rfl
                                                                           have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q14 _ _ (@Tropic.Mag.ofOne q5 q14 _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl))) _
                                                                             (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.marked q5 q14 _ _ _ (@Tropic.spot_intro q5 q14 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q9)) _
                                                                             (@Tropic.Mag.weak q5 q14 _ q20 _ _ q49 _ _ (@Tropic.spot_intro q5 q14 10 _ 15 rfl rfl) (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q7) q21))
                                                                           have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) _ _ q49 q7 q8 _ q50 (@Tropic.checked q5 q14 _ 15 rfl rfl)
                                                                           have q52 := Tropic.spot_intro q5 q14 11 (Q 510000000) 15 rfl rfl
                                                                           have q53 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                                           have q54 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q53)
                                                                           have q55 := Tropic.Mag.weak _ _ _ _ _ _ q52 _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q54)
                                                                             (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10))
                                                                           have q56 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) 15 rfl rfl
                                                                           have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) _ _ q52 q54 q8 _ q55 q56
                                                                           have q67 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 13 _ 15 rfl rfl) q2 _
                                                                             (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) _ _ q17 (@Tropic.Op.subRow q5 _ q2)) _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27))
                                                                           have q69 := Tropic.spot_intro q5 q14 13 (Tropic.Op.sub q5 (Q 502000000) q2) 15 rfl rfl
                                                                           have q70 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Q 502000000) q2)) (Tropic.Op.leSub q5 (Q 502000000) q2) bl
                                                                           have q81 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 15 4)))))))) 15 rfl rfl
                                                                           have q85 := fun (q1 : ¬Scale.Mod G q2) => have q59 := (fun (q29 : Tropic.Cmp q5 q20 q2 (Q 502000000)) => have q30 := (Tropic.Mag.plus _ _ _ _ q16 _
                                                                             (@Tropic.Mag.plus q5 q14 _ _ q22 _ (@Tropic.Mag.weak q5 q14 _ q20 q2 _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) _ _ q17 q29
                                                                             (@Tropic.Step.cmp_z q5 _ q2 q6 q1) q21)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) _ _
                                                                             (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) q1 q8 _ q30 (@Tropic.checked q5 q14 _ 15 rfl rfl) :); have q48 := (Tropic.Mag.joinOut _ _ _ _
                                                                             (Tropic.Mag.joinOut _ _ _ _ q31 q39) q47 :); have q58 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q51) q57 :); (Tropic.Mag.finish _ _ q58 :) :);
                                                                             have q60 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q17 q59) 3 :); have q64 := (fun
                                                                             (q23 : ¬Tropic.Cmp q5 q20 q2 q13) => have q61 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 4 q13 15 rfl rfl) q23 :);
                                                                             have q62 := (Tropic.Lin.plus _ _ _ _ _ q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q61 :); (Tropic.Lin.finish q5 q14 false q2 true (Tropic.Pack.spot
                                                                             (Nat.pow 15 1)) (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                             (Tropic.Pack.spot (Nat.pow 15 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q62) 0
                                                                             (@Tropic.checked q5 q14 _ 15 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q13 15 rfl rfl) (Classical.byContradiction q64) (Tropic.Step.cmp_z q5
                                                                             (Scale.v G) q2 q6 q1) q21 :); have q75 := (fun (q72 : Tropic.Good q5 true false q13) => have q73 := (Tropic.Step.sign_zero _ _ q72 (@Iff.mp _ _
                                                                             (@Tropic.Op.leSub q5 q2 _) bu) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) q73 :) :);
                                                                             have q77 := (fun (q66 : ¬Tropic.Cmp q5 q20 q13 (Q 502000000)) => have q68 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
                                                                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q66) 2 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))
                                                                             (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q69 q70) :); (Tropic.Lin.finish q5 q14 true q13 false (Tropic.Pack.spot (Nat.pow 15 4))
                                                                             (Tropic.spot_intro q5 q14 4 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13))
                                                                             (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                             (Tropic.Pack.spot (Nat.pow 15 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q71) 0
                                                                             (@Tropic.checked q5 q14 _ 15 rfl rfl) q75 :) :); have q78 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) (Tropic.Step.cmp_z q5
                                                                             (Scale.v G) q2 q6 q1) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 4 q13 15 rfl rfl) _ _ q17 (Classical.byContradiction q77) q78 q21 :);
                                                                             have q80 := (Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.plus _ _ _ _ q65 _ q79) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                             (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q16 _ q80) q81 :);
                                                                             have q83 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q39) q47 :); have q84 := (Tropic.Mag.joinOut _ _ _ _
                                                                             (Tropic.Mag.joinOut _ _ _ _ q83 q51) q57 :); (Tropic.Mag.finish _ _ q84 :)
                                                                           exact Classical.byContradiction q85))).2
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := catchMax⁻¹
   let q3 := Cut.dim (Ray.cut (raw d) a)
   let q4 := Cut.dim (Ray.cut (raw d) b)
   have q5 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Q 507000000
   let q9 := Q 509000000
   let q10 := Tropic.Step.one q7
   have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) (Q_gap q5)
   have q12 := Tropic.Step.cmp_link q7 (Scale.v polish) q9 q10 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
   let q13 := Q 1000
   let q14 := Q 2000
   let q15 := Tropic.Mag.join q7 q13 q14
   let q16 := Q 500000000
   let q17 := Q 501000000
   let q18 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q15 q16) q17
   have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q18)
   have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
   let q21 := Q 502000000
   let q22 := warm ^ 2
   let q23 := Scale.R.val (Scale.res G q22)
   let q24 := Scale.R.val q3
   have q26 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 510000000 rfl
   let q27 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q28 := Tropic.Step.one q27
   have q29 := @Iff.mp _ (¬Tropic.Cmp q27 q17 (Q 510000000) q28) (@Iff.refl _) (Q_gap q26)
   have q30 := Tropic.Step.cmp_link q27 (Scale.v G) (Q 510000000) q28 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q29)
   have q31 := Tropic.spot_intro q27 ({ base := 13, env := Tropic.fork q27 1 (Tropic.fork q27 0 (fun h => q28) fun h => Q 510000000) (Tropic.fork q27 2 (fun h => q22) (Tropic.fork q27 3 (fun h => q17) fun h =>
     Tropic.Step.cost q27 q17)) }) 0 q28 13 rfl rfl
   have q32 := Tropic.spot_intro q27 ({ base := 13, env := Tropic.fork q27 1 (Tropic.fork q27 0 (fun h => q28) fun h => Q 510000000) (Tropic.fork q27 2 (fun h => q22) (Tropic.fork q27 3 (fun h => q17) fun h =>
     Tropic.Step.cost q27 q17)) }) 1 (Q 510000000) 13 rfl rfl
   have q33 := Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ q31 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q29) (@Tropic.Mag.rightMark q27 _ q17 _ (@Tropic.Mag.rootMark q27 _))
   have q34 := Tropic.checked q27 ({ base := 13, env := Tropic.fork q27 1 (Tropic.fork q27 0 (fun h => q28) fun h => Q 510000000) (Tropic.fork q27 2 (fun h => q22) (Tropic.fork q27 3 (fun h => q17) fun h => Tropic.Step.cost q27 q17)) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1))))) 13 rfl rfl
   have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q32 q29 q30 _ q33 q34
   let q37 := Tropic.Step.zero q27
   have q39 := fun (q36 : Tropic.Good q27 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q27 true true q17) (Tropic.Op.ltNot q27 q37 q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q27 q17 true q36)
   have q40 := Tropic.spot_intro q27 ({ base := 13, env := Tropic.fork q27 1 (Tropic.fork q27 0 (fun h => q28) fun h => Q 510000000) (Tropic.fork q27 2 (fun h => q22) (Tropic.fork q27 3 (fun h => q17) fun h =>
     Tropic.Step.cost q27 q17)) }) 3 q17 13 rfl rfl
   have q41 := Tropic.spot_intro q27 ({ base := 13, env := Tropic.fork q27 1 (Tropic.fork q27 0 (fun h => q28) fun h => Q 510000000) (Tropic.fork q27 2 (fun h => q22) (Tropic.fork q27 3 (fun h => q17) fun h =>
     Tropic.Step.cost q27 q17)) }) 2 q22 13 rfl rfl
   have q42 := Tropic.Mag.ofPow _ _ _ _ q40 _ _ q41 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22) q39
   have q43 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q27 q17 (Scale.v G)) _ q42
   have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q27 _ _ _ (@Tropic.Mag.ofOne q27 _ _ q31)) _ q43
   have q45 := Tropic.spot_intro q27 ({ base := 13, env := Tropic.fork q27 1 (Tropic.fork q27 0 (fun h => q28) fun h => Q 510000000) (Tropic.fork q27 2 (fun h => q22) (Tropic.fork q27 3 (fun h => q17) fun h =>
     Tropic.Step.cost q27 q17)) }) 4 (Tropic.Step.cost q27 q17) 13 rfl rfl
   have q46 := Tropic.Mag.rootMark q27 (Tropic.Mag.join q27 q17 (Scale.v G))
   have q47 := Tropic.Mag.marked _ _ _ _ _ q45 (Tropic.Mag.leftMark _ _ _ _ q46)
   have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q47 2) _ (@Tropic.Mag.times q27 _ _ _ (@Tropic.Mag.weak q27 _ _ _ q17 _ q40 _ _ q45 (@Tropic.Step.cost_lb q27 q17) q39 (@Tropic.Mag.twoMark q27 _)) 2)
   have q51 := fun (q25 : ¬Scale.Mod G q22) => have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ (@Tropic.spot_intro q27 _ 2 q22 13 rfl rfl) q25 q30 _ (Tropic.Mag.plus _ _ _ _ q44 _ q48) (@Tropic.checked q27 _ _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q49) :)
   have q52 := Classical.byContradiction q51
   let q53 := Scale.res' G q22 q52
   let q54 := Scale.R.val q53
   let q55 := q54 * q24
   let q56 := divisor.val
   let q57 := q56 * b
   let q58 := Scale.R.val (Scale.res G q57)
   let q59 := Scale.R.val q4
   have q61 := @Iff.mp _ (¬Tropic.Cmp q27 q8 q9 q28) (@Iff.refl _) (Q_gap q5)
   have q62 := Tropic.Step.cmp_link q27 (Scale.v polish) q9 q28 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q61)
   let q63 := Q 506000000
   have q64 := Tropic.Mag.rootMark q27 (Tropic.Mag.join q27 (Tropic.Mag.join q27 (Tropic.Mag.join q27 (Tropic.Mag.join q27 (Scale.v G) q21) q63) q8) q9)
   have q65 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q64)
   have q66 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q65)
   have q67 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q68 := Tropic.Op.sub q27 q57 (3 * catchMax)
   let q69 : (Tropic.Basis q27) := { base := 15, env := Tropic.fork q27 6 (Tropic.fork q27 2 (Tropic.fork q27 0 (fun h => q28) (Tropic.fork q27 1 (fun h => q57) fun h => Tropic.Step.cost q27 q21)) (Tropic.fork q27 4 (Tropic.fork q27 3
                                       (fun h => q21) fun h => q68) (Tropic.fork q27 5 (fun h => q63) fun h => Tropic.Step.cost q27 q63))) (Tropic.fork q27 9 (Tropic.fork q27 7 (fun h => q8) (Tropic.fork q27 8 (fun h =>
     Tropic.Step.cost q27 q8) fun h => q9)) (Tropic.fork q27 11 (Tropic.fork q27 10 (fun h => Tropic.Step.cost q27 q9) fun h => Q 510000000) (Tropic.fork q27 12 (fun h => 3 * catchMax) fun h => Tropic.Op.sub q27 q21 q57))) }
   have q70 := Tropic.spot_intro q27 q69 2 (Tropic.Step.cost q27 q21) 15 rfl rfl
   have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q27 _ _ _ (@Tropic.Mag.ofOne q27 _ _ (@Tropic.spot_intro q27 _ 0 q28 15 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q70 q66)
   have q72 := @Nat.le_of_ble_eq_true (Nat.succ 2000) 502000000 rfl
   have q73 := @Iff.mp _ (¬Tropic.Cmp q27 q14 q21 q28) (@Iff.refl _) (Q_gap q72)
   let q74 := Tropic.Step.two q27
   have q75 := Tropic.Mag.twoMark q27 (Tropic.Mag.join q27 (Tropic.Mag.join q27 (Tropic.Mag.join q27 (Tropic.Mag.join q27 (Scale.v G) q21) q63) q8) q9)
   have q76 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q27 q69 3 q21 15 rfl rfl) _ _ q70 (Tropic.Step.cost_lb q27 q21) (Tropic.Step.cmp_z _ _ _ _ q73) q75
   have q78 := Tropic.spot_intro q27 q69 12 (3 * catchMax) 15 rfl rfl
   have q79 := Tropic.Op.scaleMul q27 3 q21 (3 * catchMax) 1 3 rfl (Tropic.Op.castRow q27 3)
   have q80 := Tropic.Lin.rscale _ _ _ _ q78 _ _ (Tropic.spot_intro q27 q69 3 q21 15 rfl rfl) _ _ q79
   have q81 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q27 q69 4 q68 15 rfl rfl) _ _ q78 _ _ (Tropic.spot_intro q27 q69 1 q57 15 rfl rfl) (Tropic.Op.subRow q27 q57 (3 * catchMax))
   have q82 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q80) _ q81
   have q86 := @Nat.le_of_ble_eq_true (Nat.succ 502000000) 506000000 rfl
   have q87 := @Iff.mp _ (¬Tropic.Cmp q27 q21 q63 q28) (@Iff.refl _) (Q_gap q86)
   have q88 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q27 q69 5 q63 15 rfl rfl) _ _ (@Tropic.spot_intro q27 q69 6 _ 15 rfl rfl) (Tropic.Step.cost_lb q27 q63) (Tropic.Step.cmp_z _ _ _ _ q87) q75
   have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q27 q69 _ q63 _ (@Tropic.spot_intro q27 q69 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q27 _ _ q63 q65)) _ q88
   have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q27 q69 _ _ (@Tropic.Mag.ofOne q27 q69 _ (Tropic.spot_intro q27 q69 0 q28 15 rfl rfl))) _ q89
   have q91 := Tropic.checked q27 q69 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
   have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q27 q69 0 q28 15 rfl rfl) _ _ (Tropic.spot_intro q27 q69 5 q63 15 rfl rfl) q87 q62 _ q90 q91
   have q93 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 507000000 rfl
   have q94 := @Iff.mp _ (¬Tropic.Cmp q27 q63 q8 q28) (@Iff.refl _) (Q_gap q93)
   have q95 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q27 q69 7 q8 15 rfl rfl) _ _ (@Tropic.spot_intro q27 q69 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q27 q8) (Tropic.Step.cmp_z _ _ _ _ q94) q75
   have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q27 q69 _ q8 _ (@Tropic.spot_intro q27 q69 8 _ 15 rfl rfl) (@Tropic.Mag.rightMark q27 _ _ q8 (Tropic.Mag.leftMark _ _ _ _ q64))) _ q95
   have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q27 q69 _ _ (@Tropic.Mag.ofOne q27 q69 _ (Tropic.spot_intro q27 q69 0 q28 15 rfl rfl))) _ q96
   have q98 := Tropic.checked q27 q69 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))) 15 rfl rfl
   have q99 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q27 q69 0 q28 15 rfl rfl) _ _ (Tropic.spot_intro q27 q69 7 q8 15 rfl rfl) q94 q62 _ q97 q98
   have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q27 q69 _ _ (@Tropic.Mag.ofOne q27 q69 _ (Tropic.spot_intro q27 q69 0 q28 15 rfl rfl))) _ (@Tropic.Mag.plus q27 q69 _ _ (@Tropic.Mag.marked q27 q69 _ q9 _
     (@Tropic.spot_intro q27 q69 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q27 _ _ q9 q64)) _ (@Tropic.Mag.weak q27 q69 _ q74 q9 _ (Tropic.spot_intro q27 q69 9 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q27 q69 10 _ 15 rfl rfl)
     (@Tropic.Step.cost_lb q27 q9) (Tropic.Step.cmp_z _ _ _ _ q61) q75))
   have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q27 q69 0 q28 15 rfl rfl) _ _ (Tropic.spot_intro q27 q69 9 q9 15 rfl rfl) q61 q62 _ q101 (@Tropic.checked q27 q69 _ 15 rfl rfl)
   have q103 := Tropic.spot_intro q27 q69 11 (Q 510000000) 15 rfl rfl
   have q104 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q105 := @Iff.mp _ (¬Tropic.Cmp q27 q9 (Q 510000000) q28) (@Iff.refl _) (Q_gap q104)
   have q106 := Tropic.Mag.weak _ _ _ _ _ _ q103 _ _ (Tropic.spot_intro q27 q69 0 q28 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q105) (@Tropic.Mag.leftMark q27 _ _ q21 (Tropic.Mag.leftMark _ _ _ _ q65))
   have q107 := Tropic.checked q27 q69 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 11))))) 15 rfl rfl
   have q108 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q27 q69 0 q28 15 rfl rfl) _ _ q103 q105 q62 _ q106 q107
   have q120 := Tropic.Lin.ofZero _ _ true q68 _ (@Tropic.Lin.rzPlus q27 q69 _ (@Tropic.Lin.radd q27 q69 _ _ (@Tropic.spot_intro q27 q69 13 _ 15 rfl rfl) q57 _ (Tropic.spot_intro q27 q69 1 q57 15 rfl rfl) q21 _
     (Tropic.spot_intro q27 q69 3 q21 15 rfl rfl) (@Tropic.Op.subRow q27 q21 q57)) _ q82)
   have q123 := Tropic.spot_intro q27 q69 13 (Tropic.Op.sub q27 q21 q57) 15 rfl rfl
   have q124 := @Iff.mp _ (Tropic.Good q27 true true (Tropic.Op.sub q27 q21 q57)) (Tropic.Op.leSub q27 q21 q57) bl
   have q138 := fun (q60 : ¬Scale.Mod G q57) => have q110 := (fun (q83 : Tropic.Cmp q27 q74 q57 q21) => have q84 := (Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.plus q27 q69 _ _ q76 _ (@Tropic.Mag.weak q27 q69 _ q74 q57 _
     (Tropic.spot_intro q27 q69 1 q57 15 rfl rfl) q21 _ (Tropic.spot_intro q27 q69 3 q21 15 rfl rfl) q83 (@Tropic.Step.cmp_z q27 _ q57 q28 q60) q75)) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q27 q69 0 q28 15 rfl rfl) _ _ (Tropic.spot_intro q27 q69 1 q57 15 rfl rfl) q60 q62 _ q84 (@Tropic.checked q27 q69 _ 15 rfl rfl) :); have q100 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q85 q92) q99 :); have q109 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q100 q102) q108 :); (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q27 q69 3 q21 15 rfl rfl) q110 :); have q112 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q111 3 :); have q117 := (fun (q77 : ¬Tropic.Cmp q27 q74 q57 q68) =>
     have q113 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q27 q69 4 q68 15 rfl rfl) q77 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q113 :);
     have q115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q57 _ q82) _ q114 :); (Tropic.Lin.finish q27 q69 false q57 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q27 q69 1 q57 15 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) 3) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 4))))) q115 0 (@Tropic.checked q27 q69 _ 15 rfl rfl) (Tropic.Step.cmp_z q27 (Scale.v G) q57 q28 q60) :) :); have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q27 q69 1 q57 15 rfl rfl) _ _
     (Tropic.spot_intro q27 q69 4 q68 15 rfl rfl) (Classical.byContradiction q117) (Tropic.Step.cmp_z q27 (Scale.v G) q57 q28 q60) q75 :); have q129 := (fun (q126 : Tropic.Good q27 true false q68) =>
     have q127 := (Tropic.Step.sign_zero _ _ q126 (@Iff.mp _ _ (@Tropic.Op.leSub q27 q57 _) bu) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q117) (Tropic.Step.cmp_z q27 (Scale.v G) q57 q28 q60) q127 :) :); have q131 := (fun
     (q119 : ¬Tropic.Cmp q27 q74 q68 q21) => have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q27 q69 3 q21 15 rfl rfl) q119 :); have q122 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 3))) q121 2 :); have q125 := (Tropic.Lin.plus _ _ _ _ _ q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Lin.ofGood _ _ _ q68 _ _ _ q123 q124) :); (Tropic.Lin.finish q27 q69 true q68 false
     (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q27 q69 4 q68 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 15 3)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q120 _ q125) 0 (@Tropic.checked q27 q69 _ 15 rfl rfl) q129 :) :);
     have q132 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q117) (Tropic.Step.cmp_z q27 (Scale.v G) q57 q28 q60) :); have q133 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q27 q69 4 q68 15 rfl rfl) _ _
     (Tropic.spot_intro q27 q69 3 q21 15 rfl rfl) (Classical.byContradiction q131) q132 q75 :); have q134 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q118 _ q133) :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q27 _ 0 q28 15 rfl rfl) _ _ (@Tropic.spot_intro q27 _ 1 q57 15 rfl rfl) q60 q62 _ (Tropic.Mag.plus _ _ _ _ q71 _ q134) (@Tropic.checked q27 q69 _ 15 rfl rfl) :); have q136 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q135 q92) q99 :); have q137 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q136 q102) q108 :); (Tropic.Mag.finish _ _ q137 :)
   have q139 := Classical.byContradiction q138
   let q140 := Scale.res' G q57 q139
   let q141 := Scale.R.val q140 * q59
   let q142 := q140 * q4
   let q143 := q53 * q4
   let q144 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q142 - q143)) (@Scale.R.val G 0)
   let q145 := q13⁻¹
   let q146 := Scale.R.val (Scale.res G q145)
   let q147 := q56 * a
   let q148 := Tropic.Op.mul q7 q147 q14
   let q149 := q145 - q146
   let q150 := Scale.R.val (Scale.res G q16)
   let q152 := q14⁻¹
   have q153 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q154 := Tropic.spot_intro q27 ({ base := 11, env := Tropic.fork q27 2 (Tropic.fork q27 0 (fun h => q28) (Tropic.fork q27 1 (fun h => q147) fun h => q14)) (Tropic.fork q27 3 (fun h => q152) (Tropic.fork q27 4 (fun h => 2 * q152)
     fun h => Tropic.Op.sub q27 q147 (2 * q152))) }) 0 q28 11 rfl rfl
   have q155 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q154)
   have q157 := Tropic.Step.inv_good q27 q14 q152 rfl false false
   have q161 := fun (q156 : Tropic.Good q27 false false q14) => have q158 := (Tropic.Step.of_zero q27 q152 true (Iff.mpr q157 q156) :); have q159 := (Iff.mp (Tropic.Step.inv_good q27 q14 q152 rfl true true) q158 :);
     (@Iff.mp (0 < q14) (¬Tropic.Good q27 true true q14) (Tropic.Op.ltNot q27 q37 q14) (@And.left _ _ (@Q_large _)) q159 :)
   have q162 := Tropic.spot_intro q27 ({ base := 11, env := Tropic.fork q27 2 (Tropic.fork q27 0 (fun h => q28) (Tropic.fork q27 1 (fun h => q147) fun h => q14)) (Tropic.fork q27 3 (fun h => q152) (Tropic.fork q27 4 (fun h => 2 * q152)
     fun h => Tropic.Op.sub q27 q147 (2 * q152))) }) 2 q14 11 rfl rfl
   have q163 := Tropic.spot_intro q27 ({ base := 11, env := Tropic.fork q27 2 (Tropic.fork q27 0 (fun h => q28) (Tropic.fork q27 1 (fun h => q147) fun h => q14)) (Tropic.fork q27 3 (fun h => q152) (Tropic.fork q27 4 (fun h => 2 * q152)
     fun h => Tropic.Op.sub q27 q147 (2 * q152))) }) 3 q152 11 rfl rfl
   have q164 := Tropic.Mag.ofInv _ _ _ _ q162 _ _ q163 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q152) q161
   have q165 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q164)
   have q166 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q155 2) _ q165
   have q167 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q154 _ _ q162 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q62
   have q169 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q27 _ _ _ (@Tropic.spot_intro q27 _ 4 _ 11 rfl rfl) q152 _ q163 1 2 (@Tropic.Op.scaleMul q27 _ q152 _ 1 2 rfl (@Tropic.Op.castRow q27 2)))
   have q170 := Tropic.Lin.rzPlus _ _ _ q169 _ (@Tropic.Lin.radd q27 _ _ _ (@Tropic.spot_intro q27 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q27 _ 4 _ 11 rfl rfl) q147 _ (@Tropic.spot_intro q27 _ 1 q147 11 rfl rfl)
     (@Tropic.Op.subRow q27 q147 _))
   have q172 := Tropic.spot_intro q27 ({ base := 11, env := Tropic.fork q27 2 (Tropic.fork q27 0 (fun h => q28) (Tropic.fork q27 1 (fun h => q147) fun h => q14)) (Tropic.fork q27 3 (fun h => q152) (Tropic.fork q27 4 (fun h => 2 * q152)
     fun h => Tropic.Op.sub q27 q147 (2 * q152))) }) 5 (Tropic.Op.sub q27 q147 (2 * q152)) 11 rfl rfl
   have q173 := @Iff.mp _ (Tropic.Good q27 true true (Tropic.Op.sub q27 q147 (2 * q152))) (Tropic.Op.leSub q27 q147 (2 * q152)) au
   have q184 := fun (q151 : ¬Scale.Mod G q147) => have q178 := (fun (q176 : Tropic.Good q27 true true q147) => Tropic.Step.cmp_z q27 (Scale.v G) q147 q28 q151 (Tropic.Step.sign_zero q27 q147 al q176) :); have q180 := (fun
     (q168 : ¬Tropic.Cmp q27 q74 q147 q152) => have q171 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q163 q168) 2 :); have q174 := (Tropic.Lin.plus _ _ _ _ _ q171
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q147 _ _ _ q172 q173) :); have q175 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q147 _ q170) _ q174 :); (Tropic.Lin.finish q27
     ({ base := 11, env := Tropic.fork q27 2 (Tropic.fork q27 0 (fun h => q28) (Tropic.fork q27 1 (fun h => q147) fun h => q14)) (Tropic.fork q27 3 (fun h => q152) (Tropic.fork q27 4 (fun h => 2 * q152) fun h => Tropic.Op.sub q27 q147
     (2 * q152))) }) true q147 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q27 _ 1 q147 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q175 0
     (@Tropic.checked q27 _ _ 11 rfl rfl) q178 :) :); have q181 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q27 _ 1 q147 11 rfl rfl) _ _ q163 (Classical.byContradiction q180) (Tropic.Step.cmp_z q27 (Scale.v G) q147 q28 q151)
     (Tropic.Mag.twoMark q27 (Scale.v G)) :); have q182 := (Tropic.Mag.plus _ _ _ _ q166 _ (Tropic.Mag.plus _ _ _ _ q167 _ q181) :); have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q27 _ 0 q28 11 rfl rfl) _ _
     (@Tropic.spot_intro q27 _ 1 q147 11 rfl rfl) q151 q62 _ q182 (@Tropic.checked q27 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q183 :)
   have q185 := Classical.byContradiction q184
   let q186 := Scale.res' G q147 q185
   let q187 := q53 * q3
   let q188 := q186 + q187
   let q189 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Scale.res G q145 - q188)) (@Scale.R.val G 0)
   let q190 := q16 - q150
   let q191 := q147 - Scale.R.val (Scale.res G q147)
   let q192 := q57 - q58
   let q193 := Scale.R.val (Scale.res G q2)
   let q194 := Tropic.Op.mul q7 q193 q21
   let q195 := q2 - q193
   let q196 := Tropic.Op.mul q7 q21 q195
   let q197 := q22 - q23
   let q198 := q54 * q59
   have q199 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 2 (Tropic.Step.cost q7 q14) 37 rfl rfl
   have q200 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 1000) 2000 rfl)
   have q201 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q14 q10) (@Iff.refl _) q200
   let q202 := Tropic.Step.two q7
   have q203 := Tropic.Mag.weak _ _ _ q202 _ _ (@Tropic.spot_intro q7 _ 1 q14 37 rfl rfl) _ _ q199 (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q201) (Tropic.Mag.twoMark q7 q18)
   have q204 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q199 q20) _ q203
   have q205 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q10 37 rfl rfl))) _ q204
   have q206 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 0 q10 37 rfl rfl
   have q207 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 1 q14 37 rfl rfl
   have q208 := Tropic.checked q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                       (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                       (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                       q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                       (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))))))) 37 rfl rfl
   have q209 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q207 q201 q12 _ q205 q208
   have q210 := @Nat.le_of_ble_eq_true (Nat.succ 2000) 500000000 rfl
   have q211 := @Iff.mp _ (¬Tropic.Cmp q7 q14 q16 q10) (@Iff.refl _) (Q_gap q210)
   have q212 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 3 q16 37 rfl rfl
   have q213 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 4 (Tropic.Step.cost q7 q16) 37 rfl rfl
   have q214 := Tropic.Mag.weak _ _ _ q202 _ _ q212 _ _ q213 (Tropic.Step.cost_lb q7 q16) (Tropic.Step.cmp_z _ _ _ _ q211) (Tropic.Mag.twoMark q7 q18)
   have q215 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q18 q16 _ (@Tropic.spot_intro q7 _ 4 _ 37 rfl rfl) (@Tropic.Mag.rightMark q7 q18 q15 q16 q19)) _ q214
   have q216 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q18 _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q215
   have q217 := Tropic.checked q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                       (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                       (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                       q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                       (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))))) 37 rfl rfl
   have q218 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q212 q211 q12 _ q216 q217
   have q219 := @Nat.le_of_ble_eq_true (Nat.succ 500000000) 501000000 rfl
   have q220 := @Iff.mp _ (¬Tropic.Cmp q7 q16 q17 q10) (@Iff.refl _) (Q_gap q219)
   have q221 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 5 q17 37 rfl rfl
   have q222 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 6 (Tropic.Step.cost q7 q17) 37 rfl rfl
   have q223 := Tropic.Mag.weak _ _ _ q202 _ _ q221 _ _ q222 (Tropic.Step.cost_lb q7 q17) (Tropic.Step.cmp_z _ _ _ _ q220) (Tropic.Mag.twoMark q7 q18)
   have q224 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q18 q17 _ (@Tropic.spot_intro q7 _ 6 _ 37 rfl rfl) (@Tropic.Mag.rightMark q7 q18 _ q17 (Tropic.Mag.rootMark q7 q18))) _ q223
   have q225 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q18 _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q224
   have q226 := Tropic.checked q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                       (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                       (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                       q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                       (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))))) 37 rfl rfl
   have q227 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q221 q220 q12 _ q225 q226
   have q228 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q209 q218) q227
   let q231 := Tropic.Step.zero q7
   have q233 := @Iff.mp _ (¬Tropic.Cmp q7 q9 (Q 510000000) q10) (@Iff.refl _) (Q_gap q104)
   have q234 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 22 (Q 510000000) 37 rfl rfl
   let q235 := Tropic.Mag.join q7 q202 q13
   let q236 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q235 q14) q16) q17) q21) q63) q8) q9) (Scale.v G)
   have q237 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q236)
   have q238 := Tropic.Mag.weak _ _ _ _ _ _ q234 _ _ q206 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q233) q237
   have q239 := @Iff.mp _ (¬Tropic.Cmp q7 q202 (Q 510000000) q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q240 := Tropic.checked q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                       (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                       (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                       q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                       (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 22))))) 37 rfl rfl
   have q241 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q234 q239 q12 _ q238 q240
   have q242 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q236 _ q8 (@Tropic.Mag.leftMark q7 q236 _ q9 (@Tropic.Mag.leftMark q7 q236 _ _ (Tropic.Mag.rootMark q7 q236))))
   have q243 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q242)
   have q244 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q243)
   have q245 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q199 q244) _ (@Tropic.Mag.weak q7 _ q236 q202 q14 _ q207 _ _ q199 (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q201) (@Tropic.Mag.leftMark q7 q236 q202 q13
     (@Tropic.Mag.leftMark q7 q236 q235 q14 (Tropic.Mag.leftMark _ _ _ _ q243))))
   have q246 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q245
   have q247 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q207 q201 q12 _ q246 q208
   have q248 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q236 q16 _ q213 (@Tropic.Mag.rightMark q7 q236 _ q16 q243)) _ (@Tropic.Mag.weak q7 _ q236 q202 q16 _ q212 _ _ q213 (Tropic.Step.cost_lb q7 q16)
     (Tropic.Step.cmp_z _ _ _ _ q211) (@Tropic.Mag.leftMark q7 q236 q202 q13 (@Tropic.Mag.leftMark q7 q236 q235 q14 (Tropic.Mag.leftMark _ _ _ _ q243))))
   have q249 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q248
   have q250 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q212 q211 q12 _ q249 q217
   have q251 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q241 q247) q250
   have q252 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q236 q17 _ q222 (@Tropic.Mag.rightMark q7 q236 _ q17 (Tropic.Mag.leftMark _ _ _ _ q242))) _ (@Tropic.Mag.weak q7 _ q236 q202 q17 _ q221 _ _ q222 (Tropic.Step.cost_lb q7 q17)
     (Tropic.Step.cmp_z _ _ _ _ q220) (@Tropic.Mag.leftMark q7 q236 q202 q13 (@Tropic.Mag.leftMark q7 q236 q235 q14 (Tropic.Mag.leftMark _ _ _ _ q243))))
   have q253 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q252
   have q254 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q221 q220 q12 _ q253 q226
   have q255 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 502000000 rfl
   have q256 := @Iff.mp _ (¬Tropic.Cmp q7 q17 q21 q10) (@Iff.refl _) (Q_gap q255)
   have q257 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q243)
   have q258 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 7 q21 37 rfl rfl
   have q259 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 23 (Tropic.Step.cost q7 q21) 37 rfl rfl
   have q260 := Tropic.Mag.weak _ _ _ q202 _ _ q258 _ _ q259 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q256) (Tropic.Mag.leftMark _ _ _ _ q257)
   have q261 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q236 q21 _ (@Tropic.spot_intro q7 _ 23 _ 37 rfl rfl) (@Tropic.Mag.rightMark q7 q236 _ q21 q242)) _ q260
   have q262 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q261
   have q263 := Tropic.checked q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                       (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                       (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                       q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                       (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))))))) 37 rfl rfl
   have q264 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q258 q256 q12 _ q262 q263
   have q265 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q251 q254) q264
   have q266 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q236 _ q8 (@Tropic.Mag.leftMark q7 q236 _ q9 (@Tropic.Mag.leftMark q7 q236 _ _ (Tropic.Mag.rootMark q7 q236))))
   have q267 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 25 (Tropic.Step.cost q7 q63) 37 rfl rfl
   have q268 := @Iff.mp _ (¬Tropic.Cmp q7 q21 q63 q10) (@Iff.refl _) (Q_gap q86)
   have q269 := Tropic.Mag.weak _ _ _ q202 _ _ (@Tropic.spot_intro q7 _ 24 q63 37 rfl rfl) _ _ q267 (Tropic.Step.cost_lb q7 q63) (Tropic.Step.cmp_z _ _ _ _ q268) (Tropic.Mag.leftMark _ _ _ _ q257)
   have q270 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q267 q266) _ q269
   have q271 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q270
   have q272 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 24 q63 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (Q_gap q86)) q12 _ q271 (@Tropic.checked q7 _ _ 37 rfl rfl)
   have q273 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 27 (Tropic.Step.cost q7 q8) 37 rfl rfl
   have q274 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q236 _ q9 (@Tropic.Mag.leftMark q7 q236 _ _ (Tropic.Mag.rootMark q7 q236)))
   have q275 := @Iff.mp _ (¬Tropic.Cmp q7 q63 q8 q10) (@Iff.refl _) (Q_gap q93)
   have q276 := Tropic.Mag.weak _ _ _ q202 _ _ (@Tropic.spot_intro q7 _ 26 q8 37 rfl rfl) _ _ q273 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q275) (Tropic.Mag.leftMark _ _ _ _ q257)
   have q277 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q273 q274) _ q276
   have q278 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q277
   have q279 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 26 q8 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (Q_gap q93)) q12 _ q278 (@Tropic.checked q7 _ _ 37 rfl rfl)
   have q280 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q265 q272) q279
   have q281 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 29 (Tropic.Step.cost q7 q9) 37 rfl rfl
   have q282 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q236 _ _ (Tropic.Mag.rootMark q7 q236))
   have q283 := Tropic.Mag.weak _ _ _ q202 _ _ (@Tropic.spot_intro q7 _ 28 q9 37 rfl rfl) _ _ q281 (Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.leftMark _ _ _ _ q257)
   have q284 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q281 q282) _ q283
   have q285 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q284
   have q286 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 28 q9 37 rfl rfl) q11 q12 _ q285 (@Tropic.checked q7 _ _ 37 rfl rfl)
   have q287 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q280 q286) (@Tropic.Mag.forceOut q7 _ q236 q9 q10 _ q206 _ _ q234 q233 q12 _ q238 q240)
   have q289 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q234 q239 q12 _ (@Tropic.Mag.weak q7 _ _ _ _ _ q234 q10 _ q206 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q233) (@Tropic.Mag.rightMark q7 _ q202 _ (@Tropic.Mag.rootMark q7 _))) q240
   have q294 := fun (q290 : Tropic.Good q7 false false q13) => have q291 := (Iff.mpr (Tropic.Step.inv_good q7 q13 q145 rfl false false) q290 :); have q292 := (Iff.mp (Tropic.Step.inv_good q7 q13 q145 rfl true true)
     (Tropic.Step.of_zero q7 q145 true q291) :); (@Iff.mp (0 < q13) (¬Tropic.Good q7 true true q13) (Tropic.Op.ltNot q7 q231 q13) (@And.left _ _ (@Q_large _)) q292 :)
   have q295 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 15 q13 37 rfl rfl
   have q296 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 16 q145 37 rfl rfl
   have q297 := Tropic.Mag.ofInv _ _ _ _ q295 _ _ q296 (@Eq.refl (Hy ℝ) q145) q294
   let q298 := Tropic.Mag.join q7 q202 (Scale.v G)
   have q299 := Tropic.Mag.ofUnit _ _ q298 _ (Tropic.Mag.negUnit _ _ _ q297)
   have q300 := Tropic.Mag.strong _ _ q298 _ _ _ q206 _ _ q295 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q12
   have q301 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) 2) _ (Tropic.Mag.plus _ _ _ _ q299 _ q300)
   have q304 := fun (q288 : ¬Tropic.Cmp q7 (Scale.v G) q145 q10) => have q302 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 16 q145 37 rfl rfl) q288 q12 _ q301 (@Tropic.checked q7 _ _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q302) :)
   have q305 := Tropic.Op.impApp _ _ (@Scale.res_approx G q145) (Classical.byContradiction q304)
   have q306 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q10 q149) (@Iff.refl _) q305
   have q309 := fun (q307 : Tropic.Good q7 false false q145) => @Iff.mp (0 < q13) (¬Tropic.Good q7 true true q13) (Tropic.Op.ltNot q7 q231 q13) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q13 q145 rfl true true)
     (@Tropic.Step.of_zero q7 q145 _ q307))
   have q311 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q206))) _ (@Tropic.Mag.ofUnit q7 _ q236 _ q297)
   have q315 := fun (q232 : Tropic.Promo q7 true q145 q149) => have q310 := (Tropic.Step.cmp_link _ q202 _ _ (Tropic.Step.promo_cmp _ _ _ _ q232) q309 :); have q312 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q236 q13 _
     (@Tropic.spot_intro q7 _ 18 _ 37 rfl rfl) (@Tropic.Mag.rightMark q7 q236 q202 q13 q257)) _ (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.weak q7 _ q236 q202 q13 _ q295 _ _ (@Tropic.spot_intro q7 _ 18 _ 37 rfl rfl)
     (@Tropic.Step.cost_lb q7 q13) q294 (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.weak q7 _ q236 q202 q145 _ q296 q149 _ (@Tropic.spot_intro q7 _ 30 q149 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q232) q309
     (Tropic.Mag.leftMark _ _ _ _ q257))) :); have q313 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 30 q149 37 rfl rfl) _ _ q206 q306 q310 _ (Tropic.Mag.plus _ _ _ _ q311 _ q312) (@Tropic.checked q7 _ _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q287 q313) :)
   let q316 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q146 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q317 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q316 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q318 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q145 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q319 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q317 q318
   have q320 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q145 q146) (Tropic.X.NF.atom q7 q145) (Tropic.X.NF.atom q7 q146) q319
   have q321 := Tropic.X.D.lack q7 q145 true q149 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q145 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q316)) q320 q315
   have q322 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q145 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q323 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
   have q324 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q322 q317 q323
   have q325 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q316 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q327 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q145 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q328 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q317 q327
   have q330 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q145 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q334 := fun (q230 : ¬Tropic.Promo q7 true q145 q146) => have q326 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q7 q145 _ q146 _ (Tropic.X.NF.atom q7 q146) q230) q325 :); have q329 := (Tropic.X.D.plus _ _ _ _ _ _ q326
     (Tropic.X.D.negate _ _ _ _ _ q321 q324) q328 :); have q331 := (Tropic.X.D.doneNeg _ _ _ _ _ q329 (Tropic.X.NF.atom q7 q145) q330 :); have q332 := (Iff.mp (Tropic.Step.inv_good q7 q13 q145 rfl true true) q331 :);
     (@Iff.mp (0 < q13) (¬Tropic.Good q7 true true q13) (Tropic.Op.ltNot q7 q231 q13) (@And.left _ _ (@Q_large _)) q332 :)
   let q335 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) a (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q7))))
   have q336 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) a (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q337 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q56 _ _ _ 1 q336
   have q338 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q337 rfl
   have q339 := Tropic.X.NF.mul q7 q56 a q147 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) a (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) q335 (@Eq.refl (Hy ℝ) q147) (Tropic.X.NF.atom q7 q56) (Tropic.X.NF.atom q7 a) q338
   have q341 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q235 q13 _ (@Tropic.spot_intro q7 _ 18 _ 37 rfl rfl) (@Tropic.Mag.rightMark q7 q235 q202 q13 (@Tropic.Mag.rootMark q7 q235))) _ (@Tropic.Mag.weak q7 _ q235 q202 q13 _ q295 _ _
     (@Tropic.spot_intro q7 _ 18 _ 37 rfl rfl) (@Tropic.Step.cost_lb q7 q13) q294 (@Tropic.Mag.leftMark q7 q235 q202 q13 (@Tropic.Mag.rootMark q7 q235)))
   have q342 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q235 _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q341
   have q343 := @Iff.mp _ (¬Tropic.Cmp q7 q202 q13 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q344 := Tropic.checked q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                       (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                       (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                       q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                       (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))))))) 37 rfl rfl
   have q345 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q295 q343 q12 _ q342 q344
   have q346 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q334)
   have q354 := fun (q352 : ¬Tropic.Good q7 true false q152) => @Iff.mp (0 < q14) (¬Tropic.Good q7 true true q14) (Tropic.Op.ltNot q7 q231 q14) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q14 q152 rfl _ _)
     (@Tropic.Step.sign_cover q7 q152 q352))
   have q355 := Iff.mp (Tropic.Step.inv_good q7 q14 q152 rfl true false) (Classical.byContradiction q354)
   have q356 := Tropic.Step.prod_sign q7 q147 q14 q148 (@Eq.refl (Hy ℝ) q148) false false al q355
   have q358 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q359 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q358 rfl
   have q360 := Tropic.Op.scaleMul q7 2 q152 (2 * q152) 1 2 rfl (Tropic.Op.castRow q7 2)
   have q361 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q362 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q361 rfl
   have q363 := Tropic.X.NF.scale q7 q152 (2 * q152) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) 0 2 1 0 rfl q360 (Tropic.X.NF.atom q7 q152) q362
   have q364 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q365 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q335
   have q366 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q364 q365
   have q367 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q147 (2 * q152)) q339 q363 q366
   have q368 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q369 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) a _ _ _ 1 q368
   have q370 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q56 _ _ _ 1 q369
   have q371 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q370 (@Eq.refl Bool true)
   have q372 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q14 _ _ _ 1 q361
   have q373 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q372 rfl
   have q374 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) a
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
   have q375 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q371 q373 q374
   have q376 := Tropic.X.NF.mul _ q14 _ (Tropic.Op.mul q7 q14 (Tropic.Op.sub q7 q147 (2 * q152))) _ _ _ rfl (Tropic.X.NF.atom q7 q14) q367 q375
   have q377 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q7 q14 (Tropic.Op.sub q7 q147 (2 * q152)))
   have q378 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q147 (2 * q152))) (Tropic.Op.leSub q7 q147 (2 * q152)) au
   have q379 := Tropic.Step.prod_sign _ _ _ (Tropic.Op.mul q7 q14 (Tropic.Op.sub q7 q147 (2 * q152))) q377 _ _ q355 q378
   have q380 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q381 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) a (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q382 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q380 q381 q323
   have q383 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q148 true _ _ q376 q379) q382
   have q384 := @Eq.refl (Hy ℝ) (@Tropic.Op.mul q7 (Tropic.Op.sub q7 (Tropic.Op.mul q7 q14 q152) q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q385 := Tropic.Op.subRow q7 (Tropic.Op.mul q7 q14 q152) q10
   let q386 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q387 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q372 rfl
   have q388 := Tropic.X.NF.mul q7 q14 q152 (Tropic.Op.mul q7 q14 q152) q386 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q7))))) (@Eq.refl (Hy ℝ) (Tropic.Op.mul q7 q14 q152)) (Tropic.X.NF.atom q7 q14) (Tropic.X.NF.atom q7 q152) q387
   have q389 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q390 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
   have q391 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q389 q390
   have q392 := Tropic.X.NF.sub _ _ _ _ _ _ _ q385 q388 (Tropic.X.NF.one q7) q391
   have q393 := @Eq.refl (Hy ℝ) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q394 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q358 rfl
   have q395 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q396 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q395 (@Eq.refl Bool true)
   have q397 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
   have q398 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q394 q396 q397
   have q399 := Tropic.X.NF.mul _ _ _ _ _ _ _ q384 q392 q393 q398
   have q400 := Tropic.X.clearEq q7 q14 q152 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) rfl (Tropic.Step.cmp_z _ _ _ _ q201)
   have q401 := Tropic.Step.of_zero _ (@Tropic.Op.mul q7 (Tropic.Op.sub q7 (Tropic.Op.mul q7 q14 q152) q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) true q400
   have q402 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q358 rfl
   have q403 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q404 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q403 (@Eq.refl Bool true)
   have q405 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
   have q406 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q402 q404 q405
   have q407 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q148 _ _ _ q399 q401) q406
   have q408 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q152 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q409 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) a
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))))
   have q410 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q408 q409
   have q411 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) a (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q7))))))
   have q412 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q410 q411
   have q413 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q414 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q413 q409
   have q416 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q417 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) a _ _ _ 1 q416
   have q418 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q56 _ _ _ 1 q417
   have q419 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q418 (@Eq.refl Bool true)
   have q420 := Tropic.X.NF.mul _ q147 q14 q148 _ _ _ rfl q339 (Tropic.X.NF.atom q7 q14) q419
   have q421 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) a (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q425 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q235)
   have q431 := fun (q340 : Tropic.Cmp q7 q202 q146 q147) => have q347 := (Tropic.Step.cmp_link _ _ _ _ q340 (Tropic.Step.cmp_link _ q202 _ _ q346 q309) :); have q348 := (Tropic.Step.prod_nz q7 q147 q14 q148 rfl q347
     (Tropic.Step.cmp_z _ _ _ _ q201) :); have q349 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q7 _ 20 q147 37 (@Eq.refl (Hy ℝ) q147) rfl) _ _ q207 _ _ (@Tropic.spot_intro q7 _ 21 q148 37 rfl rfl) rfl q348 :);
     have q350 := (Tropic.Mag.ofUnit _ _ q235 _ (Tropic.Mag.negUnit _ _ _ q349) :); have q424 := (fun (q351 : ¬Tropic.Cmp q7 q202 q148 q10) => have q357 := (Tropic.X.D.small _ true _ true q10 _ (Tropic.X.NF.one q7) q351 :);
     have q415 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q357 q359) (Tropic.X.D.plus _ _ _ _ _ _ q383 q407 q412) q414 :); have q422 := (Tropic.Step.sign_zero _ _ q356 (Tropic.X.D.doneNeg _ _ _ _ _ q415 q420 q421) :);
     (Tropic.Step.prod_nz _ q147 q14 _ (@Eq.refl (Hy ℝ) q148) q347 (Tropic.Step.cmp_z _ _ _ _ q201) q422 :) :); have q426 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 21 q148 37 rfl rfl) _ _ q206
     (Classical.byContradiction q424) q348 q425 :); have q427 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q350 _ q426) _ (@Tropic.Mag.plus q7 _ q235 _ (@Tropic.Mag.weak q7 _ q235 q202 q145 _ q296 q146 _
     (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q346 q309 q425) _ (@Tropic.Mag.weak q7 _ q235 q202 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q147 _ (@Tropic.spot_intro q7 _ 20 q147 37 (@Eq.refl (Hy ℝ) q147) rfl) q340
     (Tropic.Step.cmp_link _ q202 _ _ q346 q309) q425)) :); have q428 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q235 _ (@Tropic.Mag.ofUnit q7 _ q235 _ q297) _ q341) _ q427 :);
     have q429 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q207 q201 q12 _ q428 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q345 q429) :)
   have q432 := Tropic.X.D.small q7 true q146 true q147 q335 q339 q431
   have q433 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) a (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q434 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q435 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q434
   let q436 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   let q437 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) q434
   let q438 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q437
   have q439 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) q434
   have q440 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q24 _ _ _ 1 q439
   have q441 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q440 rfl
   have q442 := Tropic.X.NF.mul q7 q23 q24 q55 q435 q436 q438 (@Eq.refl (Hy ℝ) q55) (Tropic.X.NF.atom q7 q23) (Tropic.X.NF.atom q7 q24) q441
   have q444 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q437 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q445 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) a
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q437)
   have q448 := Tropic.Mag.marked _ _ _ _ _ q199 (@Tropic.Mag.rightMark q7 _ q13 q14 (@Tropic.Mag.leftMark q7 _ q15 q150 (@Tropic.Mag.rootMark q7 _)))
   have q449 := Tropic.Mag.plus _ _ _ _ q448 _ (@Tropic.Mag.weak q7 _ _ q202 q14 _ q207 _ _ q199 (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q201) (@Tropic.Mag.twoMark q7 _))
   have q450 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q449
   have q451 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q207 q201 q12 _ q450 q208
   have q452 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ (@Tropic.Mag.marked q7 _ _ q150 _ (@Tropic.spot_intro q7 _ 31 _ 37 rfl rfl) (@Tropic.Mag.rightMark q7 _ q15 q150
     (@Tropic.Mag.rootMark q7 _)))
   have q456 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q202 q16) q17) q21) q63) q8) q9) (Scale.v G))
   have q457 := Tropic.Mag.weak _ _ _ _ _ _ q234 _ _ q206 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q233) (Tropic.Mag.rightMark _ _ _ _ q456)
   have q458 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q234 q239 q12 _ q457 q240
   have q459 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ q9 (@Tropic.Mag.leftMark q7 _ _ _ q456)))
   have q460 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q459)
   have q461 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q222 q460) _ (@Tropic.Mag.weak q7 _ _ q202 q17 _ q221 _ _ q222 (Tropic.Step.cost_lb q7 q17) (Tropic.Step.cmp_z _ _ _ _ q220) (@Tropic.Mag.leftMark q7 _ q202 q16
     (@Tropic.Mag.leftMark q7 _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q459))))
   have q462 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q461
   have q463 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q221 q220 q12 _ q462 q226
   have q464 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q21 _ q259 (@Tropic.Mag.rightMark q7 _ _ q21 q459)) _ (@Tropic.Mag.weak q7 _ _ q202 q21 _ q258 _ _ q259 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q256)
     (@Tropic.Mag.leftMark q7 _ q202 q16 (@Tropic.Mag.leftMark q7 _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q459))))
   have q465 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q464
   have q466 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q258 q256 q12 _ q465 q263
   have q467 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q458 q463) q466
   have q468 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ q9 (@Tropic.Mag.leftMark q7 _ _ _ q456)))
   have q469 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q267 q468) _ (@Tropic.Mag.weak q7 _ _ q202 q63 _ (@Tropic.spot_intro q7 _ 24 q63 37 rfl rfl) _ _ q267 (Tropic.Step.cost_lb q7 q63) (Tropic.Step.cmp_z _ _ _ _ q268)
     (@Tropic.Mag.leftMark q7 _ q202 q16 (@Tropic.Mag.leftMark q7 _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q459))))
   have q470 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q469
   have q471 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 24 q63 37 rfl rfl) q268 q12 _ q470 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true))
   have q472 := Tropic.Mag.marked _ _ _ _ _ q273 (@Tropic.Mag.rightMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ q9 (@Tropic.Mag.leftMark q7 _ _ _ q456)))
   have q473 := Tropic.Mag.plus _ _ _ _ q472 _ (@Tropic.Mag.weak q7 _ _ q202 q8 _ (@Tropic.spot_intro q7 _ 26 q8 37 rfl rfl) _ _ q273 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q275) (@Tropic.Mag.leftMark q7 _ q202 q16
     (@Tropic.Mag.leftMark q7 _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q459))))
   have q474 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q473
   have q475 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 26 q8 37 rfl rfl) q275 q12 _ q474 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true))
   have q476 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q467 q471) q475
   have q477 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q9 _ q281 (@Tropic.Mag.rightMark q7 _ _ q9 (@Tropic.Mag.leftMark q7 _ _ _ q456))) _ (@Tropic.Mag.weak q7 _ _ q202 q9 _ (@Tropic.spot_intro q7 _ 28 q9 37 rfl rfl) _ _ q281
     (Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.leftMark q7 _ q202 q16 (@Tropic.Mag.leftMark q7 _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q459))))
   have q478 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q477
   have q479 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 28 q9 37 rfl rfl) q11 q12 _ q478 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true))
   have q480 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q476 q479) (@Tropic.Mag.forceOut q7 _ _ q9 q10 _ q206 _ _ q234 q233 q12 _ q457 q240)
   have q481 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q16 _ q213 (@Tropic.Mag.rightMark q7 _ q202 q16 (@Tropic.Mag.leftMark q7 _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q459)))) _ (@Tropic.Mag.weak q7 _ _ q202 q16 _ q212 _ _ q213
     (Tropic.Step.cost_lb q7 q16) (Tropic.Step.cmp_z _ _ _ _ q211) (@Tropic.Mag.leftMark q7 _ q202 q16 (@Tropic.Mag.leftMark q7 _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q459))))
   have q482 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q481
   have q485 := fun (q455 : ¬Tropic.Cmp q7 (Scale.v G) q16 q10) => have q483 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q212 q455 q12 _ q482 q217 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q480 q483) :)
   have q486 := Tropic.Op.impApp _ _ (@Scale.res_approx G q16) (Classical.byContradiction q485)
   have q487 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q10 q190) (@Iff.refl _) q486
   have q492 := fun (q454 : Tropic.Promo q7 true q16 q190) => have q488 := (Tropic.Step.cmp_link _ q202 _ _ (Tropic.Step.promo_cmp _ _ _ _ q454) (Tropic.Step.cmp_z _ _ _ _ q211) :); have q489 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.strong q7 _ q298 q14 q10 _ q206 q16 _ q212 q211 q12) _ (@Tropic.Mag.weak q7 _ q298 q202 q16 _ q212 q190 _ (@Tropic.spot_intro q7 _ 34 q190 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q454) (Tropic.Step.cmp_z _ _ _ _ q211)
     (@Tropic.Mag.leftMark q7 q298 q202 _ (@Tropic.Mag.rootMark q7 q298))) :); have q490 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 34 q190 37 rfl rfl) _ _ q206 q487 q488 _ q489 (@Tropic.checked q7 _ _ 37 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q490) :)
   have q493 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q150 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q494 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q495 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q493 q494
   have q496 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q16 q150) (Tropic.X.NF.atom q7 q16) (Tropic.X.NF.atom q7 q150) q495
   have q497 := Tropic.X.D.lack q7 q16 true q190 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q150 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) q496 q492
   have q498 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q499 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q498 q493 q323
   have q501 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q150 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q502 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q503 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q493 q502
   have q505 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q508 := fun (q453 : ¬Tropic.Promo q7 true q16 q150) => have q500 := (Tropic.X.D.lack q7 q16 true q150 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q150 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q150) q453 :); have q504 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q500 q501) (Tropic.X.D.negate _ _ _ _ _ q497 q499) q503 :);
     have q506 := (Tropic.X.D.doneNeg _ _ _ _ _ q504 (Tropic.X.NF.atom q7 q16) q505 :); (@Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q231 q16) (@And.left _ _ (@Q_large _)) q506 :)
   have q509 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q508)
   have q510 := Tropic.Step.cmp_link _ q202 _ _ q509 (Tropic.Step.cmp_z _ _ _ _ q211)
   have q511 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 32 q150 37 rfl rfl
   have q512 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 31 (Tropic.Step.cost q7 q150) 37 rfl rfl
   have q513 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q15 q150)
   have q514 := Tropic.Mag.weak _ _ _ q202 _ _ q511 _ _ q512 (Tropic.Step.cost_lb q7 q150) q510 q513
   have q515 := Tropic.Mag.plus _ _ _ _ q514 _ (@Tropic.Mag.weak q7 _ _ q202 q16 _ q212 q150 _ q511 q509 (Tropic.Step.cmp_z _ _ _ _ q211) q513)
   have q516 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q212 q211 q12 _ (Tropic.Mag.plus _ _ _ _ q452 _ q515) (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true))
   have q519 := fun (q517 : Tropic.Cmp q7 q150 q10 q189) => Iff.mp (@Iff.refl _) l (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q517)
   have q521 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 18 (Tropic.Step.cost q7 q13) 37 rfl rfl
   have q522 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ q15 q150 (@Tropic.Mag.rootMark q7 _))
   have q523 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ q297) _ (Tropic.Mag.marked _ _ _ _ _ q521 q522)
   have q524 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q206))) _ q523
   have q528 := fun (q447 : Tropic.Cmp q7 q202 q146 q189) => have q520 := (Tropic.Step.cmp_link _ _ _ _ q447 (Tropic.Step.cmp_link _ q202 _ _ q346 q309) :); have q525 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 _ _ q202 q13 _ q295 _ _ q521 (@Tropic.Step.cost_lb q7 q13) q294 q513) _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.weak q7 _ _ q202 q145 _ q296 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q346 q309 q513) _
     (@Tropic.Mag.weak q7 _ _ q202 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q189 _ (@Tropic.spot_intro q7 _ 33 q189 37 rfl rfl) q447 (Tropic.Step.cmp_link _ q202 _ _ q346 q309) q513)) :);
     have q526 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 33 q189 37 rfl rfl) _ _ q206 q519 q520 _ (Tropic.Mag.plus _ _ _ _ q524 _ q525) (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true)) :);
     have q527 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q451 q516) q526 :); (Tropic.Mag.finish _ _ q527 :)
   have q529 := Tropic.X.D.small q7 true q146 true q189 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q189 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (Tropic.X.NF.atom q7 q189) q528
   have q530 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q189 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q531 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q316
   let q532 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val (Scale.res G q147)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q533 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q532
   have q534 := Tropic.Op.subRow q7 q146 (Scale.R.val q186 + Scale.R.val q187)
   have q535 := Tropic.X.NF.atom q7 (Scale.R.val (Scale.res G q147))
   have q536 := @Eq.refl (Hy ℝ) (Scale.R.val q186 + Scale.R.val q187)
   have q537 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q532) q438
   have q538 := Tropic.X.NF.add q7 (Scale.R.val (Scale.res G q147)) q55 (Scale.R.val q186 + Scale.R.val q187) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q532) q438 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q532) q438) q536 q535 q442 q537
   have q539 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q532 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q540 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q531
   have q541 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q437 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q542 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q541 q540
   have q543 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q539 q542 q540
   have q544 := Tropic.X.NF.sub q7 q146 (Scale.R.val q186 + Scale.R.val q187) (q146 - Scale.R.val q188) q531 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q532) q438)
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q533 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q437) q531)) q534 (Tropic.X.NF.atom q7 q146) q538 q543
   have q545 := Tropic.Op.subRow q7 q189 (q146 - Scale.R.val q188)
   have q546 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q532 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q547 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q444 q317 q323
   have q548 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q546 q547 q323
   have q549 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q189 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q550 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q548 q549
   have q551 := Tropic.X.NF.sub _ _ _ _ _ _ _ q545 (Tropic.X.NF.atom q7 q189) q544 q550
   have q552 := Tropic.X.D.good _ true q146 false _ _ q551 (@Tropic.Op.maxX q7 _ q231)
   have q566 := fun (q554 : ¬Tropic.Cmp q7 (Scale.v G) q147 q10) => have q556 := (Tropic.Mag.ofUnit _ _ q298 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofMul q7 _ q147 _ (@Tropic.spot_intro q7 _ 20 q147 37 (@Eq.refl
     (Hy ℝ) q147) rfl) q14 _ q207 q148 _ (@Tropic.spot_intro q7 _ 21 q148 37 (@Eq.refl (Hy ℝ) q148) rfl) (@Eq.refl (Hy ℝ) q148) (@Tropic.Step.prod_nz q7 q147 q14 q148 (@Eq.refl (Hy ℝ) q148) (Tropic.Step.cmp_z _ _ _ _ q554)
     (Tropic.Step.cmp_z _ _ _ _ q201)))) :); have q561 := (fun (q555 : Tropic.Cmp q7 q202 q148 q10) => have q557 := (Tropic.Mag.plus _ _ _ _ q556 _ (@Tropic.Mag.weak q7 _ q298 q202 q148 _ (@Tropic.spot_intro q7 _ 21 q148 37 (@Eq.refl
     (Hy ℝ) q148) rfl) q10 _ q206 q555 (@Tropic.Step.prod_nz q7 q147 q14 q148 (@Eq.refl (Hy ℝ) q148) (Tropic.Step.cmp_z _ _ _ _ q554) (Tropic.Step.cmp_z _ _ _ _ q201)) (@Tropic.Mag.leftMark q7 q298 q202 _
     (@Tropic.Mag.rootMark q7 q298))) :); have q558 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q298 _ (@Tropic.Mag.ofUnit q7 _ q298 _ (@Tropic.Mag.ofOne q7 _ _ q206)) _
     (@Tropic.Mag.strong q7 _ q298 q13 q10 _ q206 q14 _ q207 q201 q12)) _ q557 :); have q559 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 20 q147 37 (@Eq.refl (Hy ℝ) q147) rfl) q554 q12 _ q558
     (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q559) :) :); have q562 := (Tropic.X.D.small _ true _ true q10 _ (Tropic.X.NF.one q7) q561 :);
     have q563 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q562 q359) (Tropic.X.D.plus _ _ _ _ _ _ q383 q407 q412) q414 :); have q564 := (Tropic.Step.sign_zero _ _ q356 (Tropic.X.D.doneNeg _ _ _ _ _ q563 q420 q421) :);
     (Tropic.Step.prod_nz _ q147 q14 _ (@Eq.refl (Hy ℝ) q148) (Tropic.Step.cmp_z _ _ _ _ q554) (Tropic.Step.cmp_z _ _ _ _ q201) q564 :)
   have q567 := Tropic.Op.impApp _ _ (@Scale.res_approx G q147) (Classical.byContradiction q566)
   have q568 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q10 q191) (@Iff.refl _) q567
   have q570 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q206))) _ (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.ofUnit q7 _ q236 _ q297) _
     (@Tropic.Mag.marked q7 _ q236 q13 _ q521 (@Tropic.Mag.rightMark q7 q236 q202 q13 q257)))
   have q574 := fun (q553 : Tropic.Promo q7 false q146 q191) => have q569 := (Tropic.Step.cmp_link _ q202 _ _ (Tropic.Step.promo_cmp _ _ _ _ q553) (Tropic.Step.cmp_link _ q202 _ _ q346 q309) :); have q571 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 _ q236 q202 q13 _ q295 _ _ q521 (@Tropic.Step.cost_lb q7 q13) q294 (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.weak q7 _ q236 q202 q145 _ q296 q146 _
     (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q346 q309 (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.weak q7 _ q236 q202 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q191 _ (@Tropic.spot_intro q7 _ 35 q191 37 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q553) (Tropic.Step.cmp_link _ q202 _ _ q346 q309) (Tropic.Mag.leftMark _ _ _ _ q257))) :); have q572 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 35 q191 37 rfl rfl) _ _ q206 q568 q569 _
     (Tropic.Mag.plus _ _ _ _ q570 _ q571) (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q287 q572) :)
   have q575 := Tropic.Op.subRow q7 q147 (Scale.R.val (Scale.res G q147))
   have q576 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q335
   have q577 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q539 q576
   have q578 := Tropic.X.NF.sub _ _ _ _ _ _ _ q575 q339 q535 q577
   have q579 := Tropic.X.D.lack q7 q146 false q191 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q533 q335) q578 q574
   have q580 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q438 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q316))
   have q581 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q546 q580
   have q582 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q189 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) q335
   have q583 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q438 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q316)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q335
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q189 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
   have q584 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q581 q582 q583
   have q585 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q189 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q586 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q585 q365
   have q587 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q438 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q316)) q335
   have q588 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q586 q587
   have q589 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q529 q530) (Tropic.X.D.plus _ _ _ _ _ _ q552 q579 q584) q588
   have q590 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q316)
   have q591 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q541 q590
   have q592 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) a (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q593 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q316)
   have q594 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q591 q592 q593
   have q597 := fun (q229 : ¬Tropic.Cmp q7 q202 q146 q55) => have q443 := (Tropic.X.D.small q7 true q146 true q55 q438 q442 q229 :); have q446 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q432 q433)
     (Tropic.X.D.negate _ _ _ _ _ q443 q444) q445 :); have q595 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q446 q589 q594) (Tropic.X.NF.atom q7 q146) q317 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q334) q595 :)
   have q598 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q597) (Tropic.Step.cmp_link _ q202 _ _ q346 q309)
   have q599 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 8 q23 37 rfl rfl
   have q600 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 9 q24 37 rfl rfl
   have q601 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 10 q55 37 rfl rfl
   have q602 := Tropic.Mag.ofMul _ _ _ _ q599 _ _ q600 _ _ q601 (@Eq.refl (Hy ℝ) q55) q598
   let q604 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q7))))
   have q605 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q606 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q56 _ _ _ 1 q605
   have q607 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q606 rfl
   have q608 := Tropic.X.NF.mul q7 q56 b q57 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) q604 (@Eq.refl (Hy ℝ) q57) (Tropic.X.NF.atom q7 q56) (Tropic.X.NF.atom q7 b) q607
   have q609 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q610 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q611 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q610
   have q612 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q611
   have q613 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q609 q612
   have q614 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q21 q57) (Tropic.X.NF.atom q7 q21) q608 q613
   have q615 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q21 q57)) (Tropic.Op.leSub q7 q21 q57) bl
   have q616 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q610 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q617 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q616 q609 q323
   have q618 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q614 q615) q617
   have q624 := fun (q622 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_z _ _ _ _ q256 (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q21 q2 rfl _ _) q622)
   let q630 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q24
   have q634 := fun (q631 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q24) => have q632 := (Tropic.Step.prod_right q7 q23 q24 q55 rfl (@Iff.mp _ _ (@Tropic.Op.eqZero q7 q24) q631) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q597) (Tropic.Step.cmp_link _ q202 _ _ q346 q309) q632 :)
   have q635 := Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q3) (Iff.mpr (@Iff.refl _) q634)
   have q637 := fun (q629 : ¬Tropic.Cmp q7 (Scale.v G) q10 q630) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q630) (@Iff.refl _) q635 (@Iff.mpr _ _ (@Iff.refl _) q629)
   have q642 := fun (q640 : Tropic.Good q7 false false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q597) (Tropic.Step.cmp_link _ q202 _ _ q346 q309) (Tropic.Step.prod_right q7 q23 q24 q55 rfl q640)
   have q646 := fun (q644 : ¬Tropic.Good q7 true false q2) => @Iff.mp (0 < q21) (¬Tropic.Good q7 true true q21) (Tropic.Op.ltNot q7 q231 q21) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q21 q2 rfl _ _)
     (@Tropic.Step.sign_cover q7 q2 q644))
   have q647 := Iff.mp (Tropic.Step.inv_good q7 q21 q2 rfl true false) (Classical.byContradiction q646)
   have q651 := Tropic.Mag.ofUnit _ _ q298 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofInv q7 _ q21 _ q258 q2 _ (@Tropic.spot_intro q7 _ 42 q2 37 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q256)))
   have q652 := Tropic.Mag.plus _ _ _ _ q651 _ (@Tropic.Mag.strong q7 _ q298 q17 q10 _ q206 q21 _ q258 q256 q12)
   have q653 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q298 _ (@Tropic.Mag.ofUnit q7 _ q298 _ (@Tropic.Mag.ofOne q7 _ _ q206)) 2) _ q652
   have q656 := fun (q650 : ¬Tropic.Cmp q7 (Scale.v G) q2 q10) => have q654 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 42 q2 37 rfl rfl) q650 q12 _ q653 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q654) :)
   have q657 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q656)
   have q658 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q10 q195) (@Iff.refl _) q657
   have q662 := Tropic.Mag.ofUnit _ _ q18 _ (@Tropic.Mag.ofMul q7 _ q17 _ q221 q17 _ q221 q22 _ (@Tropic.spot_intro q7 _ 17 q22 37 rfl rfl) (@Tropic.Op.powTwo q7 q17) (@Tropic.Step.prod_nz q7 q17 q17 q22 (@Tropic.Op.powTwo q7 q17)
     (Tropic.Step.cmp_z _ _ _ _ q220) (Tropic.Step.cmp_z _ _ _ _ q220)))
   have q663 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q18 _ q297) _ q662
   have q664 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q602) _ q663
   have q665 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q18 q202 q13 _ q295 _ _ q521 (@Tropic.Step.cost_lb q7 q13) q294 (Tropic.Mag.twoMark q7 q18)) _ (@Tropic.Mag.times q7 _ q18 _ (@Tropic.Mag.marked q7 _ q18 q17 _ q222
     (@Tropic.Mag.rightMark q7 q18 _ q17 (Tropic.Mag.rootMark q7 q18))) 2)
   have q666 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q18 q13 _ q521 (@Tropic.Mag.leftMark q7 q18 q13 q14 (Tropic.Mag.leftMark _ _ _ _ q19))) _ q665
   have q675 := fun (q671 : ¬Tropic.Promo q7 true q146 q55) => have q672 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.plus q7 _ q146 _ _ _ (Tropic.X.D.negate _ _ _ _ _ q432 q433) (@Tropic.X.D.negate q7 _ q146 q438 _
     (@Tropic.X.D.lack q7 q146 _ q55 q438 q442 q671) q444) q445) q589 q594 :); have q673 := (Tropic.X.D.doneNeg _ _ _ _ _ q672 (Tropic.X.NF.atom q7 q146) q317 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q334) q673 :)
   let q676 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q17 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q677 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q17 _ _ _ 1 1 q358
   have q678 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q677 rfl
   have q679 := Tropic.X.NF.mul _ q17 q17 q22 _ _ _ (Tropic.Op.powTwo q7 q17) (Tropic.X.NF.atom q7 q17) (Tropic.X.NF.atom q7 q17) q678
   have q681 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q17 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q684 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q202 q17) q21) q63) q8) q9) (Scale.v G))
   have q685 := Tropic.Mag.weak _ _ _ _ _ _ q234 _ _ q206 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q233) (Tropic.Mag.rightMark _ _ _ _ q684)
   have q686 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q234 q239 q12 _ q685 q240
   have q687 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ q9 (@Tropic.Mag.leftMark q7 _ _ _ q684)))
   have q688 := Tropic.Mag.marked _ _ _ _ _ q259 (Tropic.Mag.rightMark _ _ _ _ q687)
   have q689 := Tropic.Mag.plus _ _ _ _ q688 _ (@Tropic.Mag.weak q7 _ _ q202 q21 _ q258 _ _ q259 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q256) (@Tropic.Mag.leftMark q7 _ q202 q17 (@Tropic.Mag.leftMark q7 _ _ q21 q687)))
   have q690 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q689
   have q691 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q258 q256 q12 _ q690 q263
   have q692 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ q9 (@Tropic.Mag.leftMark q7 _ _ _ q684)))
   have q693 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q267 q692) _ (@Tropic.Mag.weak q7 _ _ q202 q63 _ (@Tropic.spot_intro q7 _ 24 q63 37 rfl rfl) _ _ q267 (Tropic.Step.cost_lb q7 q63) (Tropic.Step.cmp_z _ _ _ _ q268)
     (@Tropic.Mag.leftMark q7 _ q202 q17 (@Tropic.Mag.leftMark q7 _ _ q21 q687)))
   have q694 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q693
   have q695 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 24 q63 37 rfl rfl) q268 q12 _ q694 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true))
   have q696 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q686 q691) q695
   have q697 := Tropic.Mag.marked _ _ _ _ _ q273 (@Tropic.Mag.rightMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ q9 (@Tropic.Mag.leftMark q7 _ _ _ q684)))
   have q698 := Tropic.Mag.plus _ _ _ _ q697 _ (@Tropic.Mag.weak q7 _ _ q202 q8 _ (@Tropic.spot_intro q7 _ 26 q8 37 rfl rfl) _ _ q273 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q275) (@Tropic.Mag.leftMark q7 _ q202 q17
     (@Tropic.Mag.leftMark q7 _ _ q21 q687)))
   have q699 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q698
   have q700 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 26 q8 37 rfl rfl) q275 q12 _ q699 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true))
   have q701 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q9 _ q281 (@Tropic.Mag.rightMark q7 _ _ q9 (@Tropic.Mag.leftMark q7 _ _ _ q684))) _ (@Tropic.Mag.weak q7 _ _ q202 q9 _ (@Tropic.spot_intro q7 _ 28 q9 37 rfl rfl) _ _ q281
     (Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.leftMark q7 _ q202 q17 (@Tropic.Mag.leftMark q7 _ _ q21 q687)))
   have q702 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q701
   have q703 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 28 q9 37 rfl rfl) q11 q12 _ q702 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true))
   have q704 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q696 q700) q703
   have q705 := Tropic.Mag.joinOut _ _ _ _ q704 (@Tropic.Mag.forceOut q7 _ _ q9 q10 _ q206 _ _ q234 q233 q12 _ q685 q240)
   have q706 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q202 q17) q21) q63) q8) q9) (Scale.v G)) _ (@Tropic.Mag.ofOne q7 _ _ q206)
   have q707 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q202 q17) q21) q63) q8) q9) (Scale.v G)) _
     (@Tropic.Mag.ofMul q7 _ q17 _ q221 q17 _ q221 q22 _ (@Tropic.spot_intro q7 _ 17 q22 37 rfl rfl) (Tropic.Op.powTwo q7 q17) (@Tropic.Step.prod_nz q7 q17 q17 q22 (Tropic.Op.powTwo q7 q17) (Tropic.Step.cmp_z _ _ _ _ q220)
     (Tropic.Step.cmp_z _ _ _ _ q220)))
   have q708 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.marked q7 _ _ q17 _ q222 (@Tropic.Mag.rightMark q7 _ q202 q17 (@Tropic.Mag.leftMark q7 _ _ q21 q687))) 2
   have q709 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q7 _ _ q202 q17 _ q221 _ _ q222 (Tropic.Step.cost_lb q7 q17) (Tropic.Step.cmp_z _ _ _ _ q220) (@Tropic.Mag.leftMark q7 _ q202 q17 (@Tropic.Mag.leftMark q7 _ _ q21 q687))) 2
   have q710 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q706 _ q707) _ (Tropic.Mag.plus _ _ _ _ q708 _ q709)
   have q713 := fun (q683 : ¬Tropic.Cmp q7 (Scale.v G) q22 q10) => have q711 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 17 q22 37 rfl rfl) q683 q12 _ q710 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q705 q711) :)
   have q714 := Tropic.Op.impApp _ _ (@Scale.res_approx G q22) (Classical.byContradiction q713)
   have q715 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q10 q197) (@Iff.refl _) q714
   have q718 := fun (q716 : Tropic.Good q7 false false q23) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q597) (Tropic.Step.cmp_link _ q202 _ _ q346 q309) (Tropic.Step.prod_left q7 q23 q24 q55 rfl q716)
   have q720 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q206))) 2
   have q721 := Tropic.Mag.plus _ _ _ _ q720 _ (@Tropic.Mag.ofUnit q7 _ q236 _ q602)
   have q722 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q236 _ q24 _ q600 q10 _ q206 (@Tropic.X.G.upper q7 _ q24 (@XRTrop.val G q3) (@Eq.refl Bool true)) q642 q237) _ (@Tropic.Mag.ofUnit q7 _ q236 _ q297)
   have q728 := fun (q682 : Tropic.Promo q7 false q23 q197) => have q719 := (Tropic.Step.cmp_link _ q202 _ _ (Tropic.Step.promo_cmp _ _ _ _ q682) q718 :); have q723 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 _ q236 q202 q145 _ q296 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q346 q309 (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.weak q7 _ q236 q202 q146 _
     (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q55 _ q601 (Classical.byContradiction q597) (Tropic.Step.cmp_link _ q202 _ _ q346 q309) (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.weak q7 _ q236 q202 q23 _ q599 q197 _
     (@Tropic.spot_intro q7 _ 43 q197 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q682) q718 (Tropic.Mag.leftMark _ _ _ _ q257))) :); have q724 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q236 _
     (@Tropic.Mag.marked q7 _ q236 q13 _ q521 (@Tropic.Mag.rightMark q7 q236 q202 q13 q257)) _ (@Tropic.Mag.weak q7 _ q236 q202 q13 _ q295 _ _ q521 (@Tropic.Step.cost_lb q7 q13) q294 (Tropic.Mag.leftMark _ _ _ _ q257))) _ q723 :);
     have q725 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q721 _ q722) _ q724 :); have q726 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 43 q197 37 rfl rfl) _ _ q206 q715 q719 _ q725 (@Tropic.checked q7 _ _ 37 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q287 q726) :)
   have q729 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q434 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q730 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q676
   have q731 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q729 q730
   have q732 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q22 q23) q679 (Tropic.X.NF.atom q7 q23) q731
   have q733 := Tropic.X.D.lack q7 q23 false q197 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q434) q676) q732 q728
   have q734 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q17 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q735 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q434)
   have q736 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q734 q735
   have q741 := fun (q670 : ¬Tropic.Cmp q7 q202 q23 q22) => have q680 := (Tropic.X.D.small q7 true q23 true q22 q676 q679 q670 :); have q737 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q680 q681) q733 q736 :);
     have q738 := (Tropic.X.D.doneNeg _ _ _ _ _ q737 (Tropic.X.NF.atom q7 q23) q729 :); have q739 := (Tropic.Step.prod_sign q7 q23 q24 q55 rfl true false q738 (@Iff.mp _ _ (@RTrop.le G _ q3) (@Cut.dim_nonneg G κ C E _)) :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q675) q739 :)
   have q742 := Tropic.Mag.weak _ _ _ _ _ _ q599 _ _ (@Tropic.spot_intro q7 _ 17 q22 37 rfl rfl) (Classical.byContradiction q741) q718 (Tropic.Mag.twoMark q7 q18)
   have q743 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q18 q202 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q55 _ q601 (Classical.byContradiction q597) (Tropic.Step.cmp_link _ q202 _ _ q346 q309)
     (Tropic.Mag.twoMark q7 q18)) _ q742
   have q750 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q751 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q752 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q751
   have q753 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q21 _ _ _ 1 q752
   have q754 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q753 rfl
   have q755 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) q610
   have q756 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q193 _ _ _ 1 q755
   have q757 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q756 rfl
   let q758 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q21 (nat_lit 1) q751)
   let q759 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q193 (nat_lit 1) q610
   have q760 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q758 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q759)
   have q761 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q754 q757 q760
   have q762 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q193 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q763 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q751)
   have q764 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q762 q763
   have q765 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q193) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q193) q764
   have q766 := Tropic.X.NF.mul _ q21 q195 q196 _ _ _ (@Eq.refl (Hy ℝ) q196) (Tropic.X.NF.atom q7 q21) q765 q761
   have q767 := @Eq.refl (Hy ℝ) (@Tropic.Op.mul q7 (Tropic.Op.sub q7 (Tropic.Op.mul q7 q21 q2) q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q768 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q758
   have q769 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q389 q768
   have q770 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q7 _ q10) (@Tropic.X.NF.mul q7 q21 q2 _ q611 _ q758 rfl (Tropic.X.NF.atom q7 q21) (Tropic.X.NF.atom q7 q2) q754) (Tropic.X.NF.one q7) q769
   have q771 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q758
   have q772 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q21 (nat_lit 1) q751)
   have q773 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q772 (@Eq.refl Bool true)
   have q774 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q394 q773 q771
   have q775 := Tropic.X.NF.mul _ _ _ _ _ _ _ q767 q770 q393 q774
   have q776 := Tropic.X.clearEq q7 q21 q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) rfl (Tropic.Step.cmp_z _ _ _ _ q256)
   have q777 := Tropic.Step.of_zero _ (@Tropic.Op.mul q7 (Tropic.Op.sub q7 (Tropic.Op.mul q7 q21 q2) q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) true q776
   have q778 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q21 (nat_lit 1) q751) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q779 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q389 q778 q323
   have q780 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q194 _ _ _ q775 q777) q779
   have q781 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q782 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q778 q781
   have q783 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q759)
   have q784 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q782 q783
   have q786 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q759)
   have q787 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q389 q786
   let q789 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q193 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q790 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q610
   have q791 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q193 _ _ _ 1 q790
   have q792 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q791 rfl
   have q793 := Tropic.X.NF.mul q7 q193 q21 q194 q789 q611 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q759) (@Eq.refl (Hy ℝ) q194) (Tropic.X.NF.atom q7 q193) (Tropic.X.NF.atom q7 q21) q792
   have q794 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q759 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q801 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q206))) _ (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.ofUnit q7 _ q236 _ q602) _
     (@Tropic.Mag.ofUnit q7 _ q236 _ q297))
   have q802 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.ofMul q7 _ q17 _ q221 q17 _ q221 q22 _ (@Tropic.spot_intro q7 _ 17 q22 37 rfl rfl) (Tropic.Op.powTwo q7 q17) (@Tropic.Step.prod_nz q7 q17 q17 q22
     (Tropic.Op.powTwo q7 q17) (Tropic.Step.cmp_z _ _ _ _ q220) (Tropic.Step.cmp_z _ _ _ _ q220)))) _ (@Tropic.Mag.marked q7 _ q236 q13 _ q521 (@Tropic.Mag.rightMark q7 q236 q202 q13 q257))
   have q803 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q236 q202 q13 _ q295 _ _ q521 (@Tropic.Step.cost_lb q7 q13) q294 (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.times q7 _ q236 _ (@Tropic.Mag.marked q7 _ q236 q17 _ q222
     (@Tropic.Mag.rightMark q7 q236 _ q17 (Tropic.Mag.leftMark _ _ _ _ q242))) 2)
   have q804 := Tropic.Mag.plus _ _ _ _ q801 _ (Tropic.Mag.plus _ _ _ _ q802 _ q803)
   have q817 := fun (q638 : Tropic.Promo q7 true q24 q193) => have q643 := (Tropic.Step.cmp_link _ q202 _ _ (Tropic.Step.promo_cmp _ _ _ _ q638) q642 :); have q667 := (Tropic.Mag.ofUnit _ _ q18 _ (@Tropic.Mag.negUnit q7 _ _
     (@Tropic.Mag.ofMul q7 _ q193 _ (@Tropic.spot_intro q7 _ 38 q193 37 rfl rfl) q21 _ q258 q194 _ (@Tropic.spot_intro q7 _ 39 q194 37 rfl rfl) rfl (@Tropic.Step.prod_nz q7 q193 q21 q194 rfl q643 (Tropic.Step.cmp_z _ _ _ _ q256)))) :);
     have q744 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q18 _ (@Tropic.Mag.weak q7 _ q18 q202 q24 _ q600 q193 _ (@Tropic.spot_intro q7 _ 38 q193 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q638) q642 (Tropic.Mag.twoMark q7 q18)) _
     (@Tropic.Mag.weak q7 _ q18 q202 q145 _ q296 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q346 q309 (Tropic.Mag.twoMark q7 q18))) _ q743 :); have q748 := (fun (q661 : Tropic.Cmp q7 q202 q194 q10) =>
     have q668 := (Tropic.Mag.plus _ _ _ _ q667 _ (@Tropic.Mag.weak q7 _ q18 q202 q194 _ (@Tropic.spot_intro q7 _ 39 q194 37 rfl rfl) q10 _ q206 q661 (@Tropic.Step.prod_nz q7 q193 q21 q194 rfl q643 (Tropic.Step.cmp_z _ _ _ _ q256))
     (Tropic.Mag.twoMark q7 q18)) :); have q669 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q18 _ q223 2) _ q668 :); have q745 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q664 _ q666) _
     (Tropic.Mag.plus _ _ _ _ q669 _ q744) :); have q746 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q258 q256 q12 _ q745 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q228 q746) :) :); have q749 := (Tropic.X.D.small _ true _ true q10 _ (Tropic.X.NF.one q7) q748 :); have q798 := (Tropic.Step.prod_nz q7 q193 q21 q194 rfl q643 (Tropic.Step.cmp_z _ _ _ _ q256) :);
     have q806 := (Tropic.Mag.ofUnit _ _ q236 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofMul q7 _ q193 _ (@Tropic.spot_intro q7 _ 38 q193 37 rfl rfl) q21 _ q258 q194 _ (@Tropic.spot_intro q7 _ 39 q194 37 (@Eq.refl (Hy ℝ) q194) rfl)
     (@Eq.refl (Hy ℝ) q194) q798)) :); have q808 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.weak q7 _ q236 q202 q24 _ q600 q193 _ (@Tropic.spot_intro q7 _ 38 q193 37 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q638) q642 (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.weak q7 _ q236 q202 q145 _ q296 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q346 q309 (Tropic.Mag.leftMark _ _ _ _ q257))) _
     (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.weak q7 _ q236 q202 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q55 _ q601 (Classical.byContradiction q597) (Tropic.Step.cmp_link _ q202 _ _ q346 q309)
     (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.weak q7 _ q236 q202 q23 _ q599 q22 _ (@Tropic.spot_intro q7 _ 17 q22 37 rfl rfl) (Classical.byContradiction q741) q718 (Tropic.Mag.leftMark _ _ _ _ q257))) :); have q812 := (fun
     (q649 : ¬Tropic.Good q7 true true q194) => have q796 := (fun (q660 : ¬Tropic.Promo q7 false q194 q196) => have q785 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q766 q660) q780 q784 :);
     have q788 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q749 q750) q785 q787 :); (q649 (Tropic.X.D.doneNeg _ _ _ _ _ q788 q793 q794) :) :); have q797 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q796) :);
     have q800 := (fun (q659 : Tropic.Good q7 false false q195) => Tropic.Step.cmp_link _ q202 _ _ q797 q798 (Tropic.Step.prod_right q7 q21 q195 q196 rfl q659) :); have q805 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q236 _
     (@Tropic.Mag.weak q7 _ q236 q202 q17 _ q221 _ _ q222 (Tropic.Step.cost_lb q7 q17) (Tropic.Step.cmp_z _ _ _ _ q220) (Tropic.Mag.leftMark _ _ _ _ q257)) 2) _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.ofMul q7 _ q21 _ q258 q195 _
     (@Tropic.spot_intro q7 _ 40 q195 37 rfl rfl) q196 _ (@Tropic.spot_intro q7 _ 41 q196 37 (@Eq.refl (Hy ℝ) q196) rfl) (@Eq.refl (Hy ℝ) q196) (@Tropic.Step.cmp_link q7 q202 q194 q196 q797 q798))) :);
     have q807 := (Tropic.Mag.plus _ _ _ _ q806 _ (@Tropic.Mag.weak q7 _ q236 q202 q194 _ (@Tropic.spot_intro q7 _ 39 q194 37 (@Eq.refl (Hy ℝ) q194) rfl) q196 _ (@Tropic.spot_intro q7 _ 41 q196 37 (@Eq.refl (Hy ℝ) q196) rfl) q797 q798
     (Tropic.Mag.leftMark _ _ _ _ q257)) :); have q809 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q805 _ q807) _ q808 :); have q810 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 _ 40 q195 37 rfl rfl) _ _ q206 q658 q800 _ (Tropic.Mag.plus _ _ _ _ q804 _ q809) (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q287 q810) :) :);
     have q815 := (fun (q639 : Tropic.Good q7 true false q193) => have q648 := (Tropic.Step.prod_sign _ _ _ q194 rfl _ _ q639 q647 :); have q813 := (Tropic.Step.sign_zero _ _ q648 (Classical.byContradiction q812) :);
     (Tropic.Step.prod_nz _ q193 q21 _ (@Eq.refl (Hy ℝ) q194) q643 (Tropic.Step.cmp_z _ _ _ _ q256) q813 :) :); (Tropic.Step.promo_sign _ _ _ _ q638 (Tropic.Step.sign_cover _ _ q815) :)
   have q818 := Tropic.X.D.lack q7 q24 true q193 q789 (Tropic.X.NF.atom q7 q193) q817
   have q819 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q193 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q820 := q24 - q59
   have q821 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q436
   have q822 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q823 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q822 q821
   have q824 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q24 q59) (Tropic.X.NF.atom q7 q24) (Tropic.X.NF.atom q7 q59) q823
   have q825 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q826 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q762 q825
   have q827 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q436 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q828 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q826 q827
   have q829 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q820 q193) q824 (Tropic.X.NF.atom q7 q193) q828
   have q834 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q835 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q762 q822 q323
   have q836 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q834 q835 q323
   let q838 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q840 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q841 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q789
   have q842 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q822 q841
   have q843 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) q789
   have q844 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q842 q843
   have q846 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q847 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q762 q846
   have q849 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q853 := Tropic.X.D.good q7 true q630 false q24 q436 (Tropic.X.NF.atom q7 q24) (@Iff.mp _ _ (@RTrop.le G _ q3) (@Cut.dim_nonneg G κ C E _))
   have q854 := Tropic.X.D.doneNeg _ _ _ _ _ q853 (@Tropic.X.NF.sub q7 q231 q24 q630 _ q436 _ (@Tropic.Op.subRow q7 q231 q24) rfl (Tropic.X.NF.atom q7 q24) q849) q834
   have q859 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 11 q58 37 rfl rfl
   have q860 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 12 q59 37 rfl rfl
   have q861 := Tropic.spot_intro q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                          (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                          (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                          q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                          (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) 13 q141 37 rfl rfl
   let q874 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q875 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q874
   let q877 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q874) q604
   have q878 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q874 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q879 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q604
   have q880 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q878 q879
   have q881 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q57 q58) q608 (Tropic.X.NF.atom q7 q58) q880
   have q883 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q874 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q884 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q883 q879
   have q888 := Tropic.X.D.good q7 true q192 false q21 q611 (Tropic.X.NF.atom q7 q21) q647
   have q889 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q7 _ q192 _ _ _ q614 q615) q617
   have q891 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q604 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q874)
   have q892 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q610) q877
   have q893 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q891 q892
   have q895 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q877
   have q896 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q616 q895
   let q898 := Tropic.Op.mul q7 q2 q192
   have q901 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q202 q21) q63) q8) q9) (Scale.v G))
   have q902 := Tropic.Mag.weak _ _ _ _ _ _ q234 _ _ q206 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q233) (Tropic.Mag.rightMark _ _ _ _ q901)
   have q903 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q234 q239 q12 _ q902 q240
   have q904 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ q9 (@Tropic.Mag.leftMark q7 _ _ _ q901)))
   have q905 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ q9 (@Tropic.Mag.leftMark q7 _ _ _ q901)))
   have q906 := Tropic.Mag.weak _ _ _ q202 _ _ (@Tropic.spot_intro q7 _ 24 q63 37 rfl rfl) _ _ q267 (Tropic.Step.cost_lb q7 q63) (Tropic.Step.cmp_z _ _ _ _ q268) (Tropic.Mag.leftMark _ _ _ _ q905)
   have q907 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q267 q904) _ q906
   have q908 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q907
   have q909 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 24 q63 37 rfl rfl) q268 q12 _ q908 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true))
   have q910 := Tropic.Mag.marked _ _ _ _ _ q273 (@Tropic.Mag.rightMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ q9 (@Tropic.Mag.leftMark q7 _ _ _ q901)))
   have q911 := Tropic.Mag.plus _ _ _ _ q910 _ (@Tropic.Mag.weak q7 _ _ q202 q8 _ (@Tropic.spot_intro q7 _ 26 q8 37 rfl rfl) _ _ q273 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q275) (Tropic.Mag.leftMark _ _ _ _ q905))
   have q912 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q911
   have q913 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 26 q8 37 rfl rfl) q275 q12 _ q912 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true))
   have q914 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q903 q909) q913
   have q915 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q9 _ q281 (@Tropic.Mag.rightMark q7 _ _ q9 (@Tropic.Mag.leftMark q7 _ _ _ q901))) _ (@Tropic.Mag.weak q7 _ _ q202 q9 _ (@Tropic.spot_intro q7 _ 28 q9 37 rfl rfl) _ _ q281
     (Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.leftMark _ _ _ _ q905))
   have q916 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ q915
   have q917 := Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 28 q9 37 rfl rfl) q11 q12 _ q916 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true))
   have q918 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q914 q917) (@Tropic.Mag.forceOut q7 _ _ q9 q10 _ q206 _ _ q234 q233 q12 _ q902 q240)
   have q925 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) q790 rfl
   have q926 := Tropic.Op.scaleMul q7 3 q21 (3 * catchMax) 1 3 rfl (Tropic.Op.castRow q7 3)
   have q927 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q790 rfl
   have q928 := Tropic.X.NF.scale q7 q21 (3 * catchMax) q611 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨3, 0, 0⟩) q610) 0 3 2 0 rfl q926 (Tropic.X.NF.atom q7 q21) q927
   have q929 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q610 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
   have q930 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q929 q879
   have q931 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q57 (3 * catchMax)) q608 q928 q930
   have q932 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q57 (3 * catchMax))) (Tropic.Op.leSub q7 q57 (3 * catchMax)) bu
   have q933 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q934 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q929 q933 q323
   have q935 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q192 _ _ _ q931 q932) q934
   have q937 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) b
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) q875
   have q938 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨3, 0, 0⟩) q610) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q875 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))))
   have q939 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q937 q938
   have q940 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q875 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))))
   have q941 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q929 q940
   have q943 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q883 q609 q323
   have q955 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q236 _ (@Tropic.Mag.marked q7 _ q236 q17 _ q222 (@Tropic.Mag.rightMark q7 q236 _ q17 (Tropic.Mag.leftMark _ _ _ _ q242))) 2) _ (@Tropic.Mag.times q7 _ q236 _
     (@Tropic.Mag.weak q7 _ q236 q202 q17 _ q221 _ _ q222 (Tropic.Step.cost_lb q7 q17) (Tropic.Step.cmp_z _ _ _ _ q220) (Tropic.Mag.leftMark _ _ _ _ q257)) 2)
   have q969 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q878 q933 q323
   have q972 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q56 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) b
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
   have q973 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q878 q972
   have q975 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q610)
   have q976 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q933 q975
   have q977 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q610 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q987 := fun (q985 : Tropic.Cmp q7 q150 q10 q144) => Iff.mp (@Iff.refl _) u (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q985)
   have q1001 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q18 _ (@Tropic.Mag.marked q7 _ q18 q17 _ q222 (@Tropic.Mag.rightMark q7 q18 _ q17 (Tropic.Mag.rootMark q7 q18))) 2) _ (@Tropic.Mag.times q7 _ q18 _ q223 2)
   let q1007 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) q434
   let q1008 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q1007
   have q1009 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q59 _ _ _ 1 q439
   have q1010 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1009 rfl
   have q1011 := Tropic.X.NF.mul q7 q23 q59 q198 q435 q838 q1008 (@Eq.refl (Hy ℝ) q198) (Tropic.X.NF.atom q7 q23) (Tropic.X.NF.atom q7 q59) q1010
   have q1013 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q1007 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q1014 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) q874)
   have q1015 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) q874
   have q1016 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q59 _ _ _ 1 q1015
   have q1017 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1016 rfl
   have q1018 := Tropic.X.NF.mul q7 q58 q59 q141 q875 q838 q1014 (@Eq.refl (Hy ℝ) q141) (Tropic.X.NF.atom q7 q58) (Tropic.X.NF.atom q7 q59) q1017
   have q1019 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q1007 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1020 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q1014
   have q1021 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q1019 q1020
   have q1022 := Tropic.X.NF.sub q7 q141 q198 (Scale.R.val q142 - Scale.R.val q143) q1014 q1008 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q1014 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q1007))
     (Tropic.Op.subRow q7 q141 q198) q1018 q1011 q1021
   have q1023 := Tropic.Op.subRow q7 q144 (Scale.R.val q142 - Scale.R.val q143)
   have q1024 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) q874) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1025 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q144 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q1026 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q1024 q1025
   have q1027 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q144 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q1028 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q1026 q1013 q1027
   have q1029 := Tropic.X.NF.sub _ _ _ _ _ _ _ q1023 (Tropic.X.NF.atom q7 q144) q1022 q1028
   have q1030 := Tropic.X.D.good _ true q141 false _ _ q1029 (@Tropic.Op.maxX q7 _ q231)
   have q1032 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q144 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1033 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q144 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1034 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) q874))
   have q1035 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q1033 q1034
   have q1036 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) q874)) q1008
   have q1037 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q1035 q1036
   have q1039 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q1019 q1034
   have q1047 := Tropic.Mag.plus _ _ _ _ q663 _ (@Tropic.Mag.plus q7 _ q18 _ (@Tropic.Mag.marked q7 _ q18 q13 _ q521 (@Tropic.Mag.leftMark q7 q18 q13 q14 (Tropic.Mag.leftMark _ _ _ _ q19))) _
     (@Tropic.Mag.weak q7 _ q18 q202 q13 _ q295 _ _ q521 (@Tropic.Step.cost_lb q7 q13) q294 (Tropic.Mag.twoMark q7 q18)))
   have q1051 := Tropic.checked q7 ({ base := 37, env := Tropic.fork q7 21 (Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q14) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q14)
                                        (Tropic.fork q7 3 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q17) fun h => q21))
                                        (Tropic.fork q7 8 (fun h => q23) (Tropic.fork q7 9 (fun h => q24) fun h => q55)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q58) fun h => q59) (Tropic.fork q7 13 (fun h =>
                                        q141) (Tropic.fork q7 14 (fun h => q144) fun h => q13))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q145) (Tropic.fork q7 17 (fun h => q22) fun h => Tropic.Step.cost q7 q13)) (Tropic.fork q7 19
                                        (fun h => q146) (Tropic.fork q7 20 (fun h => q147) fun h => q148))))) (Tropic.fork q7 32 (Tropic.fork q7 26 (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => Q 510000000) fun h =>
     Tropic.Step.cost q7 q21) (Tropic.fork q7 24 (fun h => q63) (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q63) fun h => q8))) (Tropic.fork q7 29 (Tropic.fork q7 27 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 28 (fun h => q9)
     fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 30 (fun h => q149) (Tropic.fork q7 31 (fun h => Tropic.Step.cost q7 q150) fun h => q150)))) (Tropic.fork q7 38 (Tropic.fork q7 35 (Tropic.fork q7 33 (fun h => q189) (Tropic.fork q7 34
     (fun h => q190) fun h => q191)) (Tropic.fork q7 36 (fun h => q192) (Tropic.fork q7 37 (fun h => q57) fun h => q193))) (Tropic.fork q7 41 (Tropic.fork q7 39 (fun h => q194) (Tropic.fork q7 40 (fun h => q195) fun h => q196))
     (Tropic.fork q7 42 (fun h => q2) (Tropic.fork q7 43 (fun h => q197) fun h => q198))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5))
     (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))))))) 37 rfl rfl
   have q1054 := fun (q1 : ¬Scale.res G q2 < q3 - q4) => have q832 := (fun (q830 : ¬Tropic.Op.le q7 q820 q193) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q7 q193 q820) q830)) :); have q833 := (@Iff.mp _
     (Tropic.Good q7 true true (Tropic.Op.sub q7 q820 q193)) (Tropic.Op.leSub q7 q820 q193) (Classical.byContradiction q832) :); have q837 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q829 q833) q836 :); have q856 := (fun
     (q628 : ¬Tropic.Cmp q7 q202 q24 q59) => have q839 := (Tropic.X.D.small q7 true q24 true q59 q838 (Tropic.X.NF.atom q7 q59) q628 :); have q845 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q839 q840) q837 q844 :);
     have q848 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q818 q819) q845 q847 :); have q850 := (Tropic.X.D.doneNeg _ _ _ _ _ q848 (Tropic.X.NF.atom q7 q24) q849 :); have q851 := (Tropic.X.D.good q7 true q630 true q24 q436
     (Tropic.X.NF.atom q7 q24) q850 :); have q852 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q851 q834) (@Tropic.X.NF.sub q7 q231 q24 q630 _ q436 _ (@Tropic.Op.subRow q7 q231 q24) rfl (Tropic.X.NF.atom q7 q24) q849) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q637) q12 (Tropic.Step.sign_zero _ _ q852 q854) :) :); have q857 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q856) q642 :); have q868 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q7 _ q236 _ (@Tropic.Mag.marked q7 _ q236 q17 _ q222 (@Tropic.Mag.rightMark q7 q236 _ q17 (Tropic.Mag.leftMark _ _ _ _ q242))) 2) _ (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.times q7 _ q236 _
     (@Tropic.Mag.weak q7 _ q236 q202 q17 _ q221 _ _ q222 (Tropic.Step.cost_lb q7 q17) (Tropic.Step.cmp_z _ _ _ _ q220) (Tropic.Mag.leftMark _ _ _ _ q257)) 2) _ (@Tropic.Mag.weak q7 _ q236 q202 q24 _ q600 q59 _ q860
     (Classical.byContradiction q856) q642 (Tropic.Mag.leftMark _ _ _ _ q257))) :); have q956 := (Tropic.Mag.plus _ _ _ _ q955 _ (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.weak q7 _ q236 q202 q24 _ q600 q59 _ q860
     (Classical.byContradiction q856) q642 (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.weak q7 _ q236 q202 q145 _ q296 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q346 q309 (Tropic.Mag.leftMark _ _ _ _ q257))) :);
     have q961 := (fun (q620 : ¬Tropic.Cmp q7 (Scale.v G) q57 q10) => have q873 := (fun (q626 : Tropic.Cmp q7 q202 q57 q58) => have q627 := (Tropic.Step.cmp_link _ _ _ _ q626 (Tropic.Step.cmp_z _ _ _ _ q620) :);
     have q858 := (Tropic.Step.prod_nz q7 q58 q59 q141 rfl q627 q857 :); have q862 := (Tropic.Mag.ofMul _ _ _ _ q859 _ _ q860 _ _ q861 (@Eq.refl (Hy ℝ) q141) q858 :); have q863 := (Tropic.Mag.ofUnit _ _ q236 _
     (Tropic.Mag.negUnit _ _ _ q862) :); have q864 := (Tropic.Mag.plus _ _ _ _ q863 _ (@Tropic.Mag.ofUnit q7 _ q236 _ q297) :); have q865 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ q602) _ q864 :);
     have q866 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.ofMul q7 _ q17 _ q221 q17 _ q221 q22 _ (@Tropic.spot_intro q7 _ 17 q22 37 rfl rfl) (Tropic.Op.powTwo q7 q17) (@Tropic.Step.prod_nz q7 q17 q17 q22
     (Tropic.Op.powTwo q7 q17) (Tropic.Step.cmp_z _ _ _ _ q220) (Tropic.Step.cmp_z _ _ _ _ q220)))) _ (@Tropic.Mag.weak q7 _ q236 _ q141 _ q861 q10 _ q206 (@Tropic.X.G.upper q7 _ q141 (@XRTrop.val G q142)
     (@Eq.refl Bool true)) q858 q237) :); have q867 := (Tropic.Mag.plus _ _ _ _ q866 _ (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.marked q7 _ q236 q13 _ q521 (@Tropic.Mag.rightMark q7 q236 q202 q13 q257)) _
     (@Tropic.Mag.weak q7 _ q236 q202 q13 _ q295 _ _ q521 (@Tropic.Step.cost_lb q7 q13) q294 (Tropic.Mag.leftMark _ _ _ _ q257))) :); have q869 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q236 _
     (@Tropic.Mag.weak q7 _ q236 q202 q145 _ q296 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q346 q309 (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.weak q7 _ q236 q202 q146 _
     (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q55 _ q601 (Classical.byContradiction q597) (Tropic.Step.cmp_link _ q202 _ _ q346 q309) (Tropic.Mag.leftMark _ _ _ _ q257))) _ (@Tropic.Mag.plus q7 _ q236 _
     (@Tropic.Mag.weak q7 _ q236 q202 q23 _ q599 q22 _ (@Tropic.spot_intro q7 _ 17 q22 37 rfl rfl) (Classical.byContradiction q741) q718 (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.weak q7 _ q236 q202 q57 _
     (@Tropic.spot_intro q7 _ 37 q57 37 (@Eq.refl (Hy ℝ) q57) rfl) q58 _ q859 q626 (Tropic.Step.cmp_z _ _ _ _ q620) (Tropic.Mag.leftMark _ _ _ _ q257))) :); have q870 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q865 _ q867) _
     (Tropic.Mag.plus _ _ _ _ q868 _ q869) :); have q871 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q7 _ 37 q57 37 (@Eq.refl (Hy ℝ) q57) rfl) q620 q12 _ q870 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q287 q871) :) :); have q876 := (Tropic.X.D.small q7 false q57 false q58 q875 (Tropic.X.NF.atom q7 q58) q873 :); have q886 := (fun (q625 : ¬Tropic.Cmp q7 q202 q57 q192) =>
     have q882 := (Tropic.X.D.small q7 false q57 false q192 q877 q881 q625 :); have q885 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q876 q882 q884) q608 :); (Tropic.Step.cmp_z _ _ _ _ q620 q885 :) :);
     have q887 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q886) (Tropic.Step.cmp_z _ _ _ _ q620) :); have q923 := (fun (q900 : Tropic.Cmp q7 q202 q192 q21) => have q919 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 _ _ q202 q21 _ q258 _ _ q259 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q256) (Tropic.Mag.leftMark _ _ _ _ q905)) _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.weak q7 _ _ q202 q57 _
     (@Tropic.spot_intro q7 _ 37 q57 37 (@Eq.refl (Hy ℝ) q57) rfl) q192 _ (@Tropic.spot_intro q7 _ 36 q192 37 rfl rfl) (Classical.byContradiction q886) (Tropic.Step.cmp_z _ _ _ _ q620) (Tropic.Mag.leftMark _ _ _ _ q905)) _
     (@Tropic.Mag.weak q7 _ _ q202 q192 _ (@Tropic.spot_intro q7 _ 36 q192 37 rfl rfl) q21 _ q258 q900 q887 (Tropic.Mag.leftMark _ _ _ _ q905))) :); have q920 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ _ _
     (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q206)) _ (@Tropic.Mag.marked q7 _ _ q21 _ q259 (@Tropic.Mag.rightMark q7 _ q202 q21 q905))) _ q919 :); have q921 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _
     (@Tropic.spot_intro q7 _ 37 q57 37 (@Eq.refl (Hy ℝ) q57) rfl) q620 q12 _ q920 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q918 q921) :) :);
     have q924 := (Tropic.X.D.small q7 true q192 true q21 q611 (Tropic.X.NF.atom q7 q21) q923 :); have q946 := (fun (q621 : ¬Tropic.Cmp q7 q202 q192 q58) => have q890 := (Tropic.X.D.small q7 true q192 true q58 q875
     (Tropic.X.NF.atom q7 q58) q621 :); have q894 := (Tropic.X.D.plus _ _ _ _ _ _ q889 (Tropic.X.D.negate _ _ _ _ _ q890 q883) q893 :); have q897 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q888 q894 q896) q881 :);
     have q899 := (Tropic.Step.prod_sign _ _ _ q898 rfl _ _ (Classical.byContradiction q646) q897 :); have q936 := (Tropic.X.D.small q7 true q192 false q58 q875 (Tropic.X.NF.atom q7 q58) q621 :); have q942 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q924 q925) (Tropic.X.D.plus _ _ _ _ _ _ q935 q936 q939) q941 :); have q944 := (Tropic.Step.prod_sign _ _ _ q898 rfl _ _ (Classical.byContradiction q646)
     (Tropic.X.D.doneNeg _ _ _ _ _ q942 q881 q943) :); (Tropic.Step.prod_nz q7 q2 q192 q898 (@Eq.refl (Hy ℝ) q898) q624 q887 (Tropic.Step.sign_zero _ _ q899 q944) :) :); have q947 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q946) q887 :); have q948 := (Tropic.Step.prod_nz q7 q58 q59 q141 rfl q947 q857 :); have q949 := (Tropic.Mag.ofMul _ _ _ _ q859 _ _ q860 _ _ q861 (@Eq.refl (Hy ℝ) q141) q948 :);
     have q950 := (Tropic.Mag.ofUnit _ _ q236 _ (Tropic.Mag.negUnit _ _ _ q949) :); have q951 := (Tropic.Mag.plus _ _ _ _ q950 _ (@Tropic.Mag.ofUnit q7 _ q236 _ q297) :); have q952 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q7 _ q236 _ q602) _ q951 :); have q953 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q236 _ (@Tropic.Mag.ofMul q7 _ q17 _ q221 q17 _ q221 q22 _ (@Tropic.spot_intro q7 _ 17 q22 37 rfl rfl)
     (Tropic.Op.powTwo q7 q17) (@Tropic.Step.prod_nz q7 q17 q17 q22 (Tropic.Op.powTwo q7 q17) (Tropic.Step.cmp_z _ _ _ _ q220) (Tropic.Step.cmp_z _ _ _ _ q220)))) _ (@Tropic.Mag.weak q7 _ q236 _ q141 _ q861 q10 _ q206
     (@Tropic.X.G.upper q7 _ q141 (@XRTrop.val G q142) (@Eq.refl Bool true)) q948 q237) :); have q954 := (Tropic.Mag.plus _ _ _ _ q953 _ (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.marked q7 _ q236 q13 _ q521
     (@Tropic.Mag.rightMark q7 q236 q202 q13 q257)) _ (@Tropic.Mag.weak q7 _ q236 q202 q13 _ q295 _ _ q521 (@Tropic.Step.cost_lb q7 q13) q294 (Tropic.Mag.leftMark _ _ _ _ q257))) :); have q957 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.weak q7 _ q236 q202 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q55 _ q601 (Classical.byContradiction q597) (Tropic.Step.cmp_link _ q202 _ _ q346 q309)
     (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.weak q7 _ q236 q202 q23 _ q599 q22 _ (@Tropic.spot_intro q7 _ 17 q22 37 rfl rfl) (Classical.byContradiction q741) q718 (Tropic.Mag.leftMark _ _ _ _ q257))) _
     (@Tropic.Mag.plus q7 _ q236 _ (@Tropic.Mag.weak q7 _ q236 q202 q57 _ (@Tropic.spot_intro q7 _ 37 q57 37 (@Eq.refl (Hy ℝ) q57) rfl) q192 _ (@Tropic.spot_intro q7 _ 36 q192 37 rfl rfl) (Classical.byContradiction q886)
     (Tropic.Step.cmp_z _ _ _ _ q620) (Tropic.Mag.leftMark _ _ _ _ q257)) _ (@Tropic.Mag.weak q7 _ q236 q202 q192 _ (@Tropic.spot_intro q7 _ 36 q192 37 rfl rfl) q58 _ q859 (Classical.byContradiction q946) q887
     (Tropic.Mag.leftMark _ _ _ _ q257))) :); have q958 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q952 _ q954) _ (Tropic.Mag.plus _ _ _ _ q956 _ q957) :); have q959 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _
     (@Tropic.spot_intro q7 _ 37 q57 37 (@Eq.refl (Hy ℝ) q57) rfl) q620 q12 _ q958 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q287 q959) :) :);
     have q962 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q57) (Classical.byContradiction q961) :); have q963 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q10 q192) (@Iff.refl _) q962 :); have q968 := (fun
     (q619 : Tropic.Promo q7 true q21 q192) => have q964 := (Tropic.Step.cmp_link _ q202 _ _ (Tropic.Step.promo_cmp _ _ _ _ q619) (Tropic.Step.cmp_z _ _ _ _ q256) :); have q965 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.strong q7 _ q298 q17 q10 _ q206 q21 _ q258 q256 q12) _ (@Tropic.Mag.weak q7 _ q298 q202 q21 _ q258 q192 _ (@Tropic.spot_intro q7 _ 36 q192 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q619) (Tropic.Step.cmp_z _ _ _ _ q256)
     (@Tropic.Mag.leftMark q7 q298 q202 _ (@Tropic.Mag.rootMark q7 q298))) :); have q966 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 36 q192 37 rfl rfl) _ _ q206 q963 q964 _ q965 (@Tropic.checked q7 _ _ 37 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q966) :) :); have q970 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q7 q21 true q192 q877 q881 q968) q969 :); have q980 := (fun
     (q603 : ¬Tropic.Cmp q7 q202 q21 q58) => have q971 := (Tropic.X.D.small q7 true q21 true q58 q875 (Tropic.X.NF.atom q7 q58) q603 :); have q974 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q971 q883) q970 q973 :);
     have q978 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q618 q974 q976) (Tropic.X.NF.atom q7 q21) q977 :); (@Iff.mp (0 < q21) (¬Tropic.Good q7 true true q21) (Tropic.Op.ltNot q7 q231 q21) (@And.left _ _
     (@Q_large _)) q978 :) :); have q981 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q980) (Tropic.Step.cmp_z _ _ _ _ q256) :); have q982 := (Tropic.Step.prod_nz q7 q58 q59 q141 rfl q981 q857 :);
     have q983 := (Tropic.Mag.ofMul _ _ _ _ q859 _ _ q860 _ _ q861 (@Eq.refl (Hy ℝ) q141) q982 :); have q984 := (Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q983) :); have q994 := (fun (q990 : ¬Tropic.Promo q7 true q21 q58) =>
     have q991 := (Tropic.X.D.plus _ _ _ _ _ _ q618 (@Tropic.X.D.plus q7 _ q21 _ _ _ (@Tropic.X.D.negate q7 _ q21 q875 _ (@Tropic.X.D.lack q7 q21 _ q58 q875 (Tropic.X.NF.atom q7 q58) q990) q883) q970 q973) q976 :);
     have q992 := (Tropic.X.D.doneNeg _ _ _ _ _ q991 (Tropic.X.NF.atom q7 q21) q977 :); (@Iff.mp (0 < q21) (¬Tropic.Good q7 true true q21) (Tropic.Op.ltNot q7 q231 q21) (@And.left _ _ (@Q_large _)) q992 :) :); have q996 := (fun
     (q989 : ¬Tropic.Good q7 true false q58) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q994) (Tropic.Step.sign_cover _ _ q989) :); have q997 := (Tropic.Step.prod_sign q7 q58 q59 q141 rfl false false
     (Classical.byContradiction q996) (@Iff.mp _ _ (@RTrop.le G _ q4) (@Cut.dim_nonneg G κ C E _)) :); have q999 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q18 _ (@Tropic.Mag.ofMul q7 _ q23 _ q599 q59 _ q860 q198 _
     (@Tropic.spot_intro q7 _ 44 q198 37 rfl rfl) rfl (@Tropic.Step.prod_nz q7 q23 q59 q198 rfl q718 q857))) _ q662 :); have q1000 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q18 _ (@Tropic.Mag.ofUnit q7 _ q18 _
     (@Tropic.Mag.ofOne q7 _ _ q206)) _ q984) _ q999 :); have q1006 := (fun (q998 : Tropic.Cmp q7 q202 q141 q198) => have q1002 := (Tropic.Mag.plus _ _ _ _ q742 _ (@Tropic.Mag.plus q7 _ q18 _
     (@Tropic.Mag.weak q7 _ q18 q202 q21 _ q258 q58 _ q859 (Classical.byContradiction q980) (Tropic.Step.cmp_z _ _ _ _ q256) (Tropic.Mag.twoMark q7 q18)) _ (@Tropic.Mag.weak q7 _ q18 q202 q141 _ q861 q198 _
     (@Tropic.spot_intro q7 _ 44 q198 37 rfl rfl) q998 q982 (Tropic.Mag.twoMark q7 q18))) :); have q1003 := (Tropic.Mag.plus _ _ _ _ q1000 _ (Tropic.Mag.plus _ _ _ _ q1001 _ q1002) :);
     have q1004 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q258 q256 q12 _ q1003 (@Tropic.checked q7 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q228 q1004) :) :);
     have q1012 := (Tropic.X.D.small q7 true q141 true q198 q1008 q1011 q1006 :); have q1043 := (fun (q988 : ¬Tropic.Cmp q7 q202 q141 q144) => have q1031 := (Tropic.X.D.small q7 true q141 true q144 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q144 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q144) q988 :); have q1038 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q1031 q1032) q1030 q1037 :); have q1040 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1012 q1013) q1038 q1039 :); have q1041 := (Tropic.Step.sign_zero _ _ q997
     (Tropic.X.D.doneNeg _ _ _ _ _ q1040 q1018 q1024) :); (Tropic.Step.prod_nz q7 q58 q59 q141 rfl q981 q857 q1041 :) :); have q1044 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1043) q982 :);
     have q1045 := (Tropic.Mag.strong _ _ q18 _ _ _ (@Tropic.spot_intro q7 _ 14 q144 37 rfl rfl) _ _ q206 q987 q1044 :); have q1046 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q602) _ (Tropic.Mag.plus _ _ _ _ q984 _ q1045) :);
     have q1048 := (Tropic.Mag.plus _ _ _ _ q1001 _ (@Tropic.Mag.plus q7 _ q18 _ (@Tropic.Mag.weak q7 _ q18 q202 q24 _ q600 q59 _ q860 (Classical.byContradiction q856) q642 (Tropic.Mag.twoMark q7 q18)) _
     (@Tropic.Mag.weak q7 _ q18 q202 q145 _ q296 q146 _ (@Tropic.spot_intro q7 _ 19 q146 37 rfl rfl) q346 q309 (Tropic.Mag.twoMark q7 q18))) :); have q1049 := (Tropic.Mag.plus _ _ _ _ q743 _ (@Tropic.Mag.plus q7 _ q18 _
     (@Tropic.Mag.weak q7 _ q18 q202 q21 _ q258 q58 _ q859 (Classical.byContradiction q980) (Tropic.Step.cmp_z _ _ _ _ q256) (Tropic.Mag.twoMark q7 q18)) _ (@Tropic.Mag.weak q7 _ q18 q202 q141 _ q861 q144 _
     (@Tropic.spot_intro q7 _ 14 q144 37 rfl rfl) (Classical.byContradiction q1043) q982 (Tropic.Mag.twoMark q7 q18))) :); have q1050 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1046 _ q1047) _
     (Tropic.Mag.plus _ _ _ _ q1048 _ q1049) :); have q1052 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q258 q256 q12 _ q1050 q1051 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q228 q1052) :)
   exact Classical.byContradiction q1054)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
