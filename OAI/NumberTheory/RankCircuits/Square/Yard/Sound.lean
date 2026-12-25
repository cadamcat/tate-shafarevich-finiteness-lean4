-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.HX.BarExact
public import OAI.NumberTheory.RankCircuits.Square.Yard.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {z : Station} {X Y Z : z.C.Obj} {X' Y' Z' : HPrime → z.H.Obj}
  {p : HPrime}

namespace Yard.Back

variable (a : Back z X X') (b : Back z Y Y')

theorem mark_top : a.label.mark ⊤ = z.height (a.cold.pull ⊥) := by
  rw [a.mark,a.flat,sub_zero]

theorem mark_le (U : X.Sub) : a.label.mark U ≤ a.label.mark ⊤ := by
  rw [a.mark_top,a.mark]
  exact sub_le_self _ (z.Q.ht_nonneg ..)

theorem mark_mod (U : X.Sub) : z.r.Mod (max (a.label.mark U) 0) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toChassis
   let q3 := q2.toSettings
   let q4 := q3.r
   let q5 := Scale.R.val (Curve.Bundle.mark (label a) U)
   let q6 := max q5 0
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Scale.v q3.G
   let q10 := Tropic.Step.one q8
   have q11 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) q9 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
   have q12 := Tropic.Step.cmp_link q8 (Scale.v q3.sharp) q9 q10 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q11)
   let q14 := Tropic.Step.two q8
   let q15 := Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥))
   let q16 := Scale.R.val (Curve.Bundle.mark (label a) ⊤)
   let q17 := Tropic.Op.sub q8 q5 q16
   let q18 := Tropic.Step.zero q8
   let q19 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q6) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q5) fun h => q17))) (Tropic.fork q8 6
     (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Op.sub q8 q16 q15) (Tropic.fork q8 7 (fun h => Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 8 (fun h => Tropic.Op.sub q8 q6 q18) fun h => q18))) }
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 4 q17 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q16 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 3 q5 19 rfl rfl) (Tropic.Op.subRow q8 q5 q16)
   have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q19 6 _ 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 2 q15 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q16 19 rfl rfl) (Tropic.Op.subRow q8 q16 q15)
   have q22 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 7 _ 19 rfl rfl) q5 _ (Tropic.spot_intro q8 q19 3 q5 19 rfl rfl) q6 _ (Tropic.spot_intro q8 q19 1 q6 19 rfl rfl) (@Tropic.Op.subRow q8 q6 q5)) _
     (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 8 _ 19 rfl rfl) q18 _ (@Tropic.spot_intro q8 q19 9 q18 19 rfl rfl) q6 _ (Tropic.spot_intro q8 q19 1 q6 19 rfl rfl) (@Tropic.Op.subRow q8 q6 q18)))
   have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
   have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q18)
   have q28 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q8 q19 9 q18 19 rfl rfl) q27
   have q30 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 8 _ 19 rfl rfl) q18 _ (Tropic.spot_intro q8 q19 9 q18 19 rfl rfl) q6 _
     (Tropic.spot_intro q8 q19 1 q6 19 rfl rfl) (@Tropic.Op.subRow q8 q6 q18)))
   have q31 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q8 q19 9 q18 19 rfl rfl) rfl
   have q41 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q16 q15) (@Iff.mp _ _ (@RTrop.eq _ _ _) (@mark_top z X X' a)))
   have q42 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q8 q19 6 _ 19 rfl rfl) q41
   have q44 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q8 q19 8 _ 19 rfl rfl) (Tropic.Op.maxY q8 q5 q18)
   have q48 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 7 _ 19 rfl rfl) q5 _ (Tropic.spot_intro q8 q19 3 q5 19 rfl rfl) q6 _
     (Tropic.spot_intro q8 q19 1 q6 19 rfl rfl) (@Tropic.Op.subRow q8 q6 q5)))
   have q68 := Tropic.Lin.ofGood _ _ false q5 true _ _ (@Tropic.spot_intro q8 q19 6 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q16 q15) (@Iff.mp _ _ (@RTrop.eq _ _ _) (@mark_top z X X' a)))
   have q75 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))) 19 rfl rfl
   have q77 := fun (q1 : ¬Scale.Mod q4 q6) => have q35 := (fun (q29 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q6 q5)) => have q32 := (Tropic.Lin.ofGood _ _ false q6 false _ _ (@Tropic.spot_intro q8 q19 8 _ 19 rfl rfl)
     (Tropic.Op.maxComp q8 q5 q18 q29) :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q31 (Tropic.Pack.spot (Nat.pow 19 8)) q32 :); (Tropic.Lin.finish q8 q19 false q6 false (Tropic.Pack.spot (Nat.pow 19 1))
     (Tropic.spot_intro q8 q19 1 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0 (@Tropic.checked q8 q19 _ 19 rfl rfl) (@Tropic.Step.cmp_z q8 _ q6 q10 q1) :) :);
     have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :); have q37 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q8 q19 7 _ 19 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 19 9)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q26) _ q38 :); have q52 := (fun (q47 : ¬Tropic.Cmp q8 q14 q6 q5) =>
     have q49 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q19 3 q5 19 rfl rfl) q47 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q49 (Tropic.Pack.spot (Nat.pow 19 7))
     (@Tropic.Lin.ofGood q8 q19 _ q6 _ _ _ (@Tropic.spot_intro q8 q19 7 _ 19 rfl rfl) (Classical.byContradiction q35)) :); (Tropic.Lin.finish q8 q19 false q6 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q8 q19 1 q6 19 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q50) 0 (@Tropic.checked q8 q19 _ 19 rfl rfl) (@Tropic.Step.cmp_z q8 _ q6 q10 q1) :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q52) (@Tropic.Step.cmp_z q8 _ q6 q10 q1) :); have q64 := (fun (q23 : Tropic.Cmp q8 q14 q5 q17) => have q55 := (fun (q46 : Tropic.Good q8 true false q17) => have q54 := (Tropic.Step.sign_zero _ _ q46
     (@Iff.mp _ _ (@Tropic.Op.leSub q8 q5 q16) (@Iff.mp _ _ (@RTrop.le _ _ _) (@mark_le z X X' a U))) :); (Tropic.Step.cmp_link _ _ _ _ q23 q53 q54 :) :); have q57 := (fun (q24 : ¬Tropic.Promo q8 true q17 q15) =>
     have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 2 q15 19 rfl rfl) q24 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q40 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 6))) q42 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q44 _ q43 :); (Tropic.Lin.finish q8 q19 true q17 false (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q8 q19 4 q17 19 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q45) 0 (@Tropic.checked q8 q19 _ 19 rfl rfl) q55 :) :);
     have q58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57) :); have q59 := (Tropic.Step.cmp_link _ q14 _ _ q58 (Tropic.Step.cmp_link _ _ _ _ q23 q53) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q19 2 q15 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 0 q10 19 rfl rfl) (@cost z X X' a) q59 (@Tropic.Mag.rootMark q8 _) :); have q61 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.weak q8 q19 _ q14 q6 _
     (Tropic.spot_intro q8 q19 1 q6 19 rfl rfl) q5 _ (Tropic.spot_intro q8 q19 3 q5 19 rfl rfl) (Classical.byContradiction q52) (@Tropic.Step.cmp_z q8 _ q6 q10 q1) (@Tropic.Mag.twoMark q8 _)) :); have q62 := (Tropic.Mag.plus _ _ _ _ q61 _
     (@Tropic.Mag.plus q8 q19 _ _ (@Tropic.Mag.weak q8 q19 _ q14 q5 _ (Tropic.spot_intro q8 q19 3 q5 19 rfl rfl) q17 _ (Tropic.spot_intro q8 q19 4 q17 19 rfl rfl) q23 q53 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q19 _ q14 q17 _
     (Tropic.spot_intro q8 q19 4 q17 19 rfl rfl) q15 _ (Tropic.spot_intro q8 q19 2 q15 19 rfl rfl) q58 (Tropic.Step.cmp_link _ _ _ _ q23 q53) (@Tropic.Mag.twoMark q8 _))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q19 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q6 19 rfl rfl) q1 q12 _ q62 (@Tropic.checked q8 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q8 q19 4 q17 19 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q65 :); have q71 := (fun (q13 : ¬Tropic.Cmp q8 q14 q5 q15) =>
     have q67 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q19 2 q15 19 rfl rfl) q13 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q67 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 6))) q68 :); (Tropic.Lin.finish q8 q19 false q5 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q8 _ 3 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))
     (Tropic.Lin.plus _ _ _ _ _ q66 _ q69) 0 (@Tropic.checked q8 q19 _ 19 rfl rfl) q53 :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q53 :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q19 2 q15 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 0 q10 19 rfl rfl) (@cost z X X' a) q72 (Tropic.Mag.rootMark q8 (Scale.v q4)) :); have q74 := (Tropic.Mag.plus _ _ _ _ q73 _ (@Tropic.Mag.plus q8 q19 _ _
     (@Tropic.Mag.weak q8 q19 _ q14 q6 _ (Tropic.spot_intro q8 q19 1 q6 19 rfl rfl) q5 _ (Tropic.spot_intro q8 q19 3 q5 19 rfl rfl) (Classical.byContradiction q52) (@Tropic.Step.cmp_z q8 _ q6 q10 q1) (@Tropic.Mag.twoMark q8 _)) _
     (@Tropic.Mag.weak q8 q19 _ q14 q5 _ (Tropic.spot_intro q8 q19 3 q5 19 rfl rfl) q15 _ (Tropic.spot_intro q8 q19 2 q15 19 rfl rfl) (Classical.byContradiction q71) q53 (@Tropic.Mag.twoMark q8 _))) :);
     have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q6 19 rfl rfl) q1 q12 _ q74 q75 :); (Tropic.Mag.finish _ _ q76 :)
   exact Classical.byContradiction q77)

theorem pull_red (hp : z.Has p) (U : X.Sub) :
    (a.hot p).pull (a.label.red p U) = z.red₂ p (a.cold.pull U) := by
  rw [a.red]
  apply Stage.pull_send
  · rw [← a.bot hp]
    exact z.Q.red_mono _ (a.cold.pull_mono bot_le)
  · rw [← a.top hp]
    exact z.Q.red_mono _ (a.cold.pull_mono le_top)

theorem red_top (hp : z.Has p) : a.label.red p ⊤ = ⊤ := by
  apply (a.good_hot hp).inj
  rw [a.pull_red hp,a.top hp]

theorem red_mono (hp : z.Has p) : Monotone (a.label.red p) := by
  intro U V h
  apply (a.good_hot hp).le
  rw [a.pull_red hp,a.pull_red hp]
  exact z.Q.red_mono _ (a.cold.pull_mono h)

theorem B2_pos (z : Station) : (0 : z.G.R) < 2 * z.B := by
  unfold Params.B
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := q2.G
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := q2.bar
   let q6 := Scale.res q3 q5
   let q7 := 2 * q6
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Scale.v q3
   let q12 := Tropic.Step.one q10
   have q13 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.u) q5 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
   have q14 := Tropic.Step.cmp_link q10 (Scale.v q2.r) q5 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13)
   let q15 := Scale.R.val q6
   let q16 := q5 - q15
   let q17 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) (Scale.R.val q7)
   let q18 := @Tropic.Basis.mk q10 (nat_lit 19) (@Tropic.fork q10 (nat_lit 4) (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q16) fun h => q12) (Tropic.fork q10 2 (fun h => q5) (Tropic.fork q10 3 (fun h => Scale.v q2.h) fun h =>
     Tropic.Step.cost q10 (Scale.v q2.h)))) (@Tropic.fork q10 (nat_lit 7) (@Tropic.fork q10 (nat_lit 5) (fun h => q11) (@Tropic.fork q10 (nat_lit 6) (fun h => Tropic.Step.cost q10 q11) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 2) q15))) (Tropic.fork q10 8 (fun h => q15) (Tropic.fork q10 9 (fun h => q17) fun h => Tropic.Step.zero q10))))
   have q19 := Tropic.spot_intro q10 q18 4 (Tropic.Step.cost q10 (Scale.v q2.h)) 19 rfl rfl
   have q20 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v q2.r) (Scale.v q2.h)) q11)
   have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
   have q22 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.r) (Scale.v q2.h) q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
   let q23 := Tropic.Step.two q10
   have q24 := Tropic.spot_intro q10 q18 3 (Scale.v q2.h) 19 rfl rfl
   have q25 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v q2.r) (Scale.v q2.h)) q11)
   have q26 := Tropic.Mag.weak _ _ _ q23 _ _ q24 _ _ q19 (Tropic.Step.cost_lb q10 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q22) q25
   have q27 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q19 q21) _ q26
   have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ (@Tropic.spot_intro q10 _ 1 q12 19 rfl rfl))) _ q27
   have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 1 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q14 _ q28
     (@Tropic.checked q10 q18 _ 19 rfl rfl)
   have q30 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.h) q11 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
   have q31 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q10 q18 5 q11 19 rfl rfl) _ _ (@Tropic.spot_intro q10 q18 6 _ 19 rfl rfl) (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q30) q25
   have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q18 _ q11 _ (@Tropic.spot_intro q10 q18 6 _ 19 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q11 q20)) _ q31
   have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q18 _ _ (@Tropic.Mag.ofOne q10 q18 _ (Tropic.spot_intro q10 q18 1 q12 19 rfl rfl))) _ q32
   have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q18 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q10 q18 5 q11 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q14 _ q33
     (@Tropic.checked q10 q18 _ 19 rfl rfl)
   have q37 := fun (q8 : ¬Tropic.Cmp q10 q11 q5 q12) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q18 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q10 q18 2 q5 19 rfl rfl) q8 q14 _ (@Tropic.Mag.weak q10 q18 _ _ q5 _
     (Tropic.spot_intro q10 q18 2 q5 19 rfl rfl) q12 _ (Tropic.spot_intro q10 q18 1 q12 19 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.leftMark q10 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)))
     (@Tropic.checked q10 q18 _ 19 rfl rfl) :); have q36 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q34) q35 :); (Tropic.Mag.finish _ _ q36 :)
   have q38 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q5) (Classical.byContradiction q37)
   have q39 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q16) (@Iff.refl _) q38
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 q17 _ (@Tropic.spot_intro q10 q18 9 q17 19 rfl rfl) _ _ (@Tropic.spot_intro q10 q18 7 _ 19 rfl rfl) _ _
     (@Tropic.spot_intro q10 q18 10 _ 19 rfl rfl) (@Tropic.Op.subRow q10 _ _))) _ (@Tropic.Lin.rzTimes q10 q18 _ (@Tropic.Lin.radd q10 q18 q16 _ (@Tropic.spot_intro q10 q18 0 q16 19 rfl rfl) q15 _
     (@Tropic.spot_intro q10 q18 8 q15 19 rfl rfl) q5 _ (Tropic.spot_intro q10 q18 2 q5 19 rfl rfl) (@Tropic.Op.subRow q10 q5 q15)) 2)
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q10 q18 _ _ (@Tropic.spot_intro q10 q18 7 _ 19 rfl rfl) q15 _ (@Tropic.spot_intro q10 q18 8 q15 19 rfl rfl) 1 2 (@Tropic.Op.scaleMul q10 _ q15 _ 1 2 rfl
     (@Tropic.Op.castRow q10 2))) _ q41
   have q43 := Tropic.spot_intro q10 q18 10 (Tropic.Step.zero q10) 19 rfl rfl
   have q44 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q10))
   have q45 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q43 q44)
   have q48 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q10))
   have q63 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q64 := @Iff.mp (0 < q5) (¬Tropic.Good q10 true true q5) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q5) q63
   have q70 := fun (q1 : ¬0 < q7) => have q51 := (fun (q49 : @Not (@Tropic.Good q10 true true (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 2) q15))) => q1 (@Iff.mpr _ _
     (@RTrop.lt q3 _ q7) (@Iff.mpr _ _ (@Tropic.Op.ltNot q10 _ _) q49)) :); have q52 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q10 q18 7 _ 19 rfl rfl) (Classical.byContradiction q51) :); have q53 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q43 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q18 _ q17 _
     (@Tropic.Lin.radd q10 q18 q17 _ (Tropic.spot_intro q10 q18 9 q17 19 rfl rfl) _ _ (@Tropic.spot_intro q10 q18 7 _ 19 rfl rfl) _ _ q43 (@Tropic.Op.subRow q10 _ _))) _ q53 :); have q56 := (fun (q47 : ¬Tropic.Good q10 true false q17) =>
     Tropic.Lin.finish q10 q18 true q17 false (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q10 q18 9 q17 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
     (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) q54 0 (@Tropic.checked q10 q18 _ 19 rfl rfl) q47 :);
     have q58 := (fun (q46 : Tropic.Promo q10 false q5 q17) => Tropic.Step.promo_sign _ _ _ _ q46 (Classical.byContradiction q56) :); have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q18 9 q17 19 rfl rfl) q58 :);
     have q66 := (fun (q40 : ¬Tropic.Promo q10 true q5 q16) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q18 0 q16 19 rfl rfl) q40 :); have q61 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 0))) q60 2 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q59 _ q61 :); (Tropic.Lin.finish q10 q18 true q5 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q10 q18 2 q5 19 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 2))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 2))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q62) 1 (@Tropic.checked q10 q18 _ 19 rfl rfl) q64 :) :); have q67 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q66) :); have q68 := (Tropic.Step.cmp_link _ q23 _ _ q67 (Tropic.Step.cmp_z _ _ _ _ q13) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q39 q68 _ (@Tropic.Mag.plus q10 q18 q11 _ (@Tropic.Mag.strong q10 q18 q11 _ q12 _ (Tropic.spot_intro q10 q18 1 q12 19 rfl rfl) q5 _ (Tropic.spot_intro q10 q18 2 q5 19 rfl rfl) q13 q14) _
     (@Tropic.Mag.weak q10 q18 q11 q23 q5 _ (Tropic.spot_intro q10 q18 2 q5 19 rfl rfl) q16 _ (Tropic.spot_intro q10 q18 0 q16 19 rfl rfl) q67 (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.twoMark q10 q11)))
     (@Tropic.checked q10 q18 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :)
   exact Classical.byContradiction q70)

theorem dim_red (hp : z.Has p) (U : X.Sub) :
    (a.label.red p U).dim = z.G.res z.roof.double.bar * U.dim := by
  rw [← (a.good_hot hp).dim,a.pull_red hp,← a.bot hp]
  unfold Chassis.red₂
  rw [z.Q.dim_red_pos hp,z.Q.dim_red_pos hp,
    ← mul_sub,a.good.dim,z.roof.res_double]

theorem red_carries {f f'} (hf : a.label.Arrow b.label f f')
    (hp : z.Has p) (U : X.Sub) :
    (f' p).image (a.label.red p U) ≤ b.label.red p (f.image U) := by
  obtain ⟨F,h⟩ := arrow.mp hf
  apply ((h.hot hp).carries (a.good_hot hp) ..).mp
  rw [a.pull_red hp,b.pull_red hp]
  exact z.Q.red_carries _ _ _ _ ((h.cold.carries a.good ..).mpr le_rfl)

instance : z.yard.Sound where
  mod_dim a := size a
  mark_bot a := sub_self _
  mark_top a := by induction a using ind; rw [mark_top]; exact cost _
  mark_upper a := mark_mod a
  red_top a := red_top a
  dim_red a := dim_red a
  red_mono a := red_mono a
  arrow_zero a b := ⟨_, (a.cold.maps_zero b.cold), fun _ => (a.hot _).maps_zero _⟩
  arrow_add := by
    intro _ _ _ _ a b f g f' g' hf hg
    obtain ⟨F,h⟩ := hf
    obtain ⟨P,k⟩ := hg
    exact ⟨_,h.cold.add k.cold,fun hp => (h.hot hp).add (k.hot hp)⟩
  arrow_neg := by
    intro _ _ _ _ a b f f' hf
    obtain ⟨F,h⟩ := hf
    exact ⟨_,h.cold.neg,fun hp => (h.hot hp).neg⟩
  arrow_id a := ⟨_,a.cold.maps_id,fun _ => (a.hot _).maps_id⟩
  arrow_comp := by
    intro _ _ _ _ _ _ a b c f g f' g' hg hf
    obtain ⟨P,k⟩ := hg
    obtain ⟨F,h⟩ := hf
    exact ⟨_,k.cold.comp h.cold,fun hp => (k.hot hp).comp (h.hot hp)⟩
  arrow_inl a b := ⟨_,a.cold.maps_inl b.cold,fun _ => (a.hot _).maps_inl (b.hot _)⟩
  arrow_inr a b := ⟨_,a.cold.maps_inr b.cold,fun _ => (a.hot _).maps_inr (b.hot _)⟩
  arrow_fst a b := ⟨_,a.cold.maps_fst b.cold,fun _ => (a.hot _).maps_fst (b.hot _)⟩
  arrow_snd a b := ⟨_,a.cold.maps_snd b.cold,fun _ => (a.hot _).maps_snd (b.hot _)⟩
  arrow_red := by intro _ _ _ _ a b _ _ h p; exact red_carries a b h

private theorem freeLeak {G κ} {C : HX G κ} [C.Rolls] {A} {U V : C.Zone A} {B m n}
    (u : U.obj.Free B m) (v : V.obj.Free B n) (h : U ≤ V) (t) :
    (V.roll t).leak U = max (B-max t 0) 0 * (n-m) := by
  let x : V.obj.Sub := ⟨U,bot_le,h⟩
  have a : x.Free B m := (x.free_obj).mp u
  have e : (V.obj.rollIm t).zone = V.roll t := sup_bot_eq _
  rw [← e]
  change (V.obj.rollIm t).zone.leak x.zone = _
  rw [Sub.leak_zone, Sub.leak, inf_comm, a.inf_rollIm v, v.dim_rollIm, a.dim_roll]
  ring

theorem free_red (hp : z.Has p) (U : X.Sub) :
    (a.label.red p U).Free (2*z.B) U.dim := by
  refine ⟨(B2_pos z).le, fun t => ?_⟩
  rw [(a.good_hot hp).dim_roll,a.pull_red hp,← a.bot hp]
  unfold Chassis.red₂
  rw [freeLeak (z.Q.free_red hp _) (z.Q.free_red hp _)
    (z.Q.red_mono p (a.cold.pull_mono bot_le)), a.good.dim]

instance : z.yard.IsFree where
  free_red a _ hp U := by rw [z.roof.res_double]; exact free_red a hp U

end Yard.Back
end OAI.NumberTheory.RankCircuits.Square
