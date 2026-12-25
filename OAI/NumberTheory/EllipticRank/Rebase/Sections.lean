-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Print
public import OAI.NumberTheory.EllipticRank.Rebase.Spread
public import OAI.NumberTheory.EllipticRank.Rebase.Couple

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

theorem dim_slim {x} (hx : z.Slim x) :
    (b.paper.V x).dim = b.amount * z.G.res x := by
  have w := z.slim_width hx
  exact (b.fx hx).dim.trans (by rw [b.syncU.dim_restrict w,b.syncL.dim_restrict w,amount,sub_mul])

instance sections : SectionPage b.paper where
  unit_nonneg := b.amount_nonneg
  dim_V_mass hx := b.dim_slim (b.slim hx)
  dim_V_bound_mass x := by
    let y := min z.ledge (max 0 x)
    have s : z.Slim y := by unfold y; (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := Params.ledge z.toParams
                                       let q3 := min q2 (max 0 x)
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       have q6 := Tropic.Op.subRow q5 (max 0 x) (Tropic.Step.zero q5)
                                       let q7 := Tropic.Step.one q5
                                       let q8 := Tropic.Op.sub q5 q3 q2
                                       let q9 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (max 0 x) (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5)
                                                                         (Tropic.fork q5 2 (fun h => max 0 x) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 (max 0 x) q3) fun h => q3))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h =>
                                         Tropic.Op.sub q5 q2 q3) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 q7) (Tropic.fork q5 8 (fun h => q7) fun h => q8))) }
                                       have q10 := Tropic.spot_intro q5 q9 0 (Tropic.Op.sub q5 (max 0 x) (Tropic.Step.zero q5)) 11 rfl rfl
                                       have q11 := Tropic.spot_intro q5 q9 1 (Tropic.Step.zero q5) 11 rfl rfl
                                       have q12 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ (Tropic.spot_intro q5 q9 2 (max 0 x) 11 rfl rfl) q6
                                       have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q9 3 _ 11 rfl rfl) _ _ (Tropic.spot_intro q5 q9 4 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 (max 0 x) 11 rfl rfl) (Tropic.Op.subRow q5
                                         (max 0 x) q3)
                                       have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                                       have q15 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                       have q16 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ q11 (Tropic.Step.of_zero _ _ false q15)
                                       have q17 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q14) (Tropic.Pack.spot (Nat.pow 11 1)) q16
                                       have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 5 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q5 q9 4 q3 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 q9 6 q2 11 rfl rfl)
                                         (@Tropic.Op.subRow q5 q2 q3)) _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 7 _ 11 rfl rfl) q7 _ (@Tropic.spot_intro q5 q9 8 q7 11 rfl rfl) q2 _
                                         (@Tropic.spot_intro q5 q9 6 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q7)))
                                       have q22 := fun (q20 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q20)
                                       have q23 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q5 q9 8 q7 11 rfl rfl) (Classical.byContradiction q22)
                                       have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q19) (Tropic.Pack.spot (Nat.pow 11 8)) q23
                                       have q27 := fun (q25 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q2 q7)) => @Iff.mp (1 < q2) _ (Tropic.Op.ltNot q5 q7 q2) (@And.left _ _ (@Params.ledge_gaps _)) (@Iff.mpr _ _
                                         (@Tropic.Op.leSub q5 q2 q7) (@Tropic.Step.sign_cover q5 _ q25))
                                       have q28 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q5 q9 7 _ 11 rfl rfl) (Classical.byContradiction q27)
                                       have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 5 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q5 q9 4 q3 11 rfl rfl) q2 _
                                         (@Tropic.spot_intro q5 q9 6 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q3))) _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (Tropic.spot_intro q5 q9 9 q8 11 rfl rfl) q2 _
                                         (@Tropic.spot_intro q5 q9 6 q2 11 rfl rfl) q3 _ (Tropic.spot_intro q5 q9 4 q3 11 rfl rfl) (@Tropic.Op.subRow q5 q3 q2)))
                                       have q34 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q9 5 _ 11 rfl rfl) (Tropic.Op.minX q5 q2 (max 0 x))
                                       have q35 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q33) (Tropic.Pack.spot (Nat.pow 11 5)) q34
                                       have q37 := fun (q32 : ¬Tropic.Good q5 true true q8) => Tropic.Lin.finish q5 q9 true q8 true (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro q5 q9 9 q8 11 rfl rfl) (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))))
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.spot
                                         (Nat.pow 11 5))) q35 0 (@Tropic.checked q5 q9 _ 11 rfl rfl) q32
                                       have q38 := @Iff.mpr _ (Tropic.Good q5 true true q8) (Tropic.Op.leSub q5 q3 q2) (Classical.byContradiction q37)
                                       have q48 := Tropic.Lin.ofGood _ _ true q3 false _ _ q10 (Tropic.Op.maxX q5 (Tropic.Step.zero q5) x)
                                       have q50 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                         (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1))) 11 rfl rfl
                                       have q52 := fun (q1 : ¬Params.Slim z.toParams q3) => have q39 := (fun (q31 : Tropic.Good q5 true false q3) => q1 (@And.intro (0 ≤ q3) _ q31 q38) :); have q41 := (fun (q18 : ¬Tropic.Cmp q5
                                         (Tropic.Step.two q5) q3 (Tropic.Op.sub q5 q2 q3)) => have q29 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q9 5 _ 11 rfl rfl) q18 :); have q30 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q29 (Tropic.Pack.spot (Nat.pow 11 7)) q28 :); (Tropic.Lin.finish q5 q9 true q3 false (Tropic.Pack.spot (Nat.pow 11 4))
                                         (Tropic.spot_intro q5 q9 4 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
                                         (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))))) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.spot (Nat.pow 11 7))))
                                         (Tropic.Lin.plus _ _ _ _ _ q24 _ q30) 0 (@Tropic.checked q5 q9 _ 11 rfl rfl) q39 :) :); have q44 := (fun (q42 : Tropic.Good q5 false false q3) => have q43 := (@And.intro (0 ≤ q3) _
                                         (Tropic.Step.of_zero q5 q3 false q42) q38 :); (q1 q43 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q44 :); have q46 := (Tropic.Step.of_zero _ _ true
                                         (Tropic.Op.minComp q5 q2 (max 0 x) q45) :); have q47 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q5 q9 3 _ 11 rfl rfl) q46 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                         (Nat.pow 11 0)) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q47 :);
                                         (Tropic.Lin.finish q5 q9 true q3 false (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q9 4 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q49) 0 q50 q39 :)
                                       exact Classical.byContradiction q52)
    have d : b.paper.v x = b.paper.v y := by
      change b.U ⊓ z.v y ⊔ b.L = b.U ⊓ z.v (min z.ledge (max 0 y)) ⊔ b.L
      rw [max_eq_right s.1,min_eq_right s.2]
    have e : (b.paper.V x).dim = (b.paper.V y).dim := by
      let dL : b.paper.G.R := b.L.dim
      change (b.paper.v x).dim - dL = (b.paper.v y).dim - dL
      rw [d]
    rw [e,b.dim_slim s]
    exact mul_le_mul_of_nonneg_left (show z.G.res y ≤ z.B by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1
                                                              let q2 := z.toParams
                                                              let q3 := q2.toSettings
                                                              let q4 := q3.G
                                                              let q5 := Scale.res q4 y
                                                              have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                              let q9 := Scale.v q4
                                                              let q10 := q3.bar
                                                              let q11 := Tropic.Step.one q8
                                                              let q12 := (paper b).toSettings
                                                              have q13 := And.right (And.right (And.right (Settings.gaps q12)))
                                                              let q14 := q12.bar
                                                              have q15 := Tropic.Step.cmp_link q8 (Scale.v q12.r) q14 q11 (And.left q13) (@Tropic.Step.cmp_z q8 _ _ q11 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (And.right
                                                                (Settings.gaps q12)))))
                                                              let q16 := q10 - Scale.R.val (Scale.res q4 q10)
                                                              let q17 := Scale.R.val q5
                                                              let q18 := y - q17
                                                              let q19 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h => q11) fun h => q10))
                                                                                                 (Tropic.fork q8 3 (fun h => Scale.v q3.h) (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 (Scale.v q3.h)) fun h => q9))) (Tropic.fork q8 8
                                                                (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q9) (Tropic.fork q8 7 (fun h => Tropic.Op.sub q8 q17 (Scale.R.val (Params.B q2))) fun h => Scale.R.val (Params.B q2)))
                                                                (Tropic.fork q8 9 (fun h => q17) (Tropic.fork q8 10 (fun h => y) fun h => q18))) }
                                                              have q20 := Tropic.spot_intro q8 q19 4 (Tropic.Step.cost q8 (Scale.v q3.h)) 11 rfl rfl
                                                              have q21 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q3.r) (Scale.v q3.h)) q9)
                                                              have q22 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
                                                              have q23 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.r) (Scale.v q3.h) q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                                                              let q24 := Tropic.Step.two q8
                                                              have q25 := Tropic.spot_intro q8 q19 3 (Scale.v q3.h) 11 rfl rfl
                                                              have q26 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q3.r) (Scale.v q3.h)) q9)
                                                              have q27 := Tropic.Mag.weak _ _ _ q24 _ _ q25 _ _ q20 (Tropic.Step.cost_lb q8 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q23) q26
                                                              have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q20 q22) _ q27
                                                              have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q11 11 rfl rfl))) _ q28
                                                              have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 q11 11 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 3 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                (@Settings.on_h q3))) q15 _ q29 (@Tropic.checked q8 q19 _ 11 rfl rfl)
                                                              have q31 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) q9 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                              have q32 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q8 q19 5 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 6 _ 11 rfl rfl) (Tropic.Step.cost_lb q8 q9)
                                                                (Tropic.Step.cmp_z _ _ _ _ q31) q26
                                                              have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q19 _ q9 _ (@Tropic.spot_intro q8 q19 6 _ 11 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q9 q21)) _ q32
                                                              have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q19 _ _ (@Tropic.Mag.ofOne q8 q19 _ (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl))) _ q33
                                                              have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q9 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                (@Settings.on_h q3))) q15 _ q34 (@Tropic.checked q8 q19 _ 11 rfl rfl)
                                                              have q36 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (Params.bigger q2)) q10 q11) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))
                                                              have q37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 2 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                                (Tropic.Step.cmp_z _ _ _ _ q36) (@Tropic.Mag.leftMark q8 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21))
                                                              have q40 := fun (q6 : ¬Tropic.Cmp q8 q9 q10 q11) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl) _ _
                                                                (Tropic.spot_intro q8 q19 2 q10 11 rfl rfl) q6 q15 _ q37 (@Tropic.checked q8 q19 _ 11 rfl rfl) :); have q39 := (Tropic.Mag.joinOut _ _ _ _
                                                                (Tropic.Mag.joinOut _ _ _ _ q30 q35) q38 :); (Tropic.Mag.finish _ _ q39 :)
                                                              have q41 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 _) (Classical.byContradiction q40)
                                                              have q42 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q11 q16) (@Iff.refl _) q41
                                                              have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 7 _ 11 rfl rfl) _ _
                                                                (@Tropic.spot_intro q8 q19 8 _ 11 rfl rfl) q17 _ (@Tropic.spot_intro q8 q19 9 q17 11 rfl rfl) (@Tropic.Op.subRow q8 q17 _))) _ (@Tropic.Lin.radd q8 q19 q16 _
                                                                (@Tropic.spot_intro q8 q19 0 q16 11 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 8 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q8 q19 2 q10 11 rfl rfl) (@Tropic.Op.subRow q8 q10 _))
                                                              have q48 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Scale.v (Params.d q2)) q9)
                                                              have q50 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Scale.v (Params.d q2)) q9)
                                                              have q59 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 q18 _ (Tropic.spot_intro q8 q19 11 q18 11 rfl rfl) q17 _
                                                                (Tropic.spot_intro q8 q19 9 q17 11 rfl rfl) y _ (Tropic.spot_intro q8 q19 10 y 11 rfl rfl) (@Tropic.Op.subRow q8 y q17)))
                                                              have q72 := fun (q45 : Tropic.Promo q8 true q10 q17) => have q47 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) (Tropic.Step.cmp_z _ _ _ _ q36) :);
                                                                have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 9 q17 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl) (@Scale.R.mod q4 q5) q47
                                                                (Tropic.Mag.rightMark _ _ _ _ q48) :); have q51 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q8 q19 2 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 9 q17 11 rfl rfl)
                                                                (Tropic.Step.promo_cmp _ _ _ _ q45) (Tropic.Step.cmp_z _ _ _ _ q36) q50 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl) _ _
                                                                (Tropic.spot_intro q8 q19 2 q10 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q15 _ (Tropic.Mag.plus _ _ _ _ q49 _ q51)
                                                                (@Tropic.checked q8 q19 _ 11 rfl rfl) :); have q55 := (fun (q46 : ¬Tropic.Cmp q8 q9 y q11) => have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 10 y 11 rfl rfl) q46 q15 _ (@Tropic.Mag.weak q8 q19 _ _ y _
                                                                (Tropic.spot_intro q8 q19 10 y 11 rfl rfl) q11 _ (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl) (@And.right _ _ (@Plates.slim_width z qi1 y s))
                                                                (@Tropic.Step.cmp_z q8 q9 y q11 q46) (@Tropic.Mag.leftMark q8 _ _ q9 q48)) (@Tropic.checked q8 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                (Tropic.Mag.joinOut _ _ _ _ q52 q53) :) :); have q56 := (Tropic.Op.impApp _ _ (@Scale.res_approx q4 y) (Classical.byContradiction q55) :); have q57 := (@Iff.mp _
                                                                (¬Tropic.Cmp q8 q9 q11 q18) (@Iff.refl _) q56 :); have q63 := (fun (q60 : Tropic.Cmp q8 q24 q17 y) => have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q19 _ _ y _
                                                                (Tropic.spot_intro q8 q19 10 y 11 rfl rfl) q11 _ (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl) (@And.right _ _ (@Plates.slim_width z qi1 y s))
                                                                (@Tropic.Step.cmp_link q8 q24 q17 y q60 q47) (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.plus q8 q19 _ _ (@Tropic.Mag.weak q8 q19 _ q24 q10 _
                                                                (Tropic.spot_intro q8 q19 2 q10 11 rfl rfl) q17 _ (Tropic.spot_intro q8 q19 9 q17 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q45) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q19 _ q24 q17 _ (Tropic.spot_intro q8 q19 9 q17 11 rfl rfl) y _ (Tropic.spot_intro q8 q19 10 y 11 rfl rfl) q60 q47
                                                                (@Tropic.Mag.twoMark q8 _))) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 2 q10 11 rfl rfl)
                                                                (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q15 _ q61 (@Tropic.checked q8 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :);
                                                                have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q19 10 y 11 rfl rfl) q63 :); have q68 := (fun (q58 : ¬Tropic.Promo q8 false q17 q18) =>
                                                                have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 11 q18 11 rfl rfl) q58 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 11 10))) q64 (Tropic.Pack.spot (Nat.pow 11 11)) q65 :); (Tropic.Lin.finish q8 q19 true q17 true (Tropic.Pack.spot (Nat.pow 11 9))
                                                                (Tropic.spot_intro q8 q19 9 q17 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot
                                                                (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.spot
                                                                (Nat.pow 11 11)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q66) 0 (@Tropic.checked q8 q19 _ 11 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q45) :) :);
                                                                have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :); have q70 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q8 q19 q9 _ q11 _
                                                                (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl) q10 _ (Tropic.spot_intro q8 q19 2 q10 11 rfl rfl) q36 q15) _ (@Tropic.Mag.plus q8 q19 q9 _ (@Tropic.Mag.weak q8 q19 q9 q24 q10 _
                                                                (Tropic.spot_intro q8 q19 2 q10 11 rfl rfl) q17 _ (Tropic.spot_intro q8 q19 9 q17 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q45) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                (@Tropic.Mag.twoMark q8 q9)) _ (@Tropic.Mag.weak q8 q19 q9 q24 q17 _ (Tropic.spot_intro q8 q19 9 q17 11 rfl rfl) q18 _ (Tropic.spot_intro q8 q19 11 q18 11 rfl rfl) q69 q47
                                                                (@Tropic.Mag.twoMark q8 q9))) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 11 q18 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl) q57
                                                                (Tropic.Step.cmp_link _ q24 _ _ q69 q47) _ q70 (@Tropic.checked q8 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :)
                                                              have q73 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 9 q17 11 rfl rfl) q72
                                                              have q74 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q73
                                                              have q81 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                              have q82 := @Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q10) q81
                                                              have q87 := Tropic.Mag.strong _ _ q9 _ _ _ (Tropic.spot_intro q8 q19 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 2 q10 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                (@Params.gaps_d q2))) q15
                                                              have q90 := fun (q1 : ¬q5 ≤ Params.B q2) => have q77 := (fun (q75 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q17 (Scale.R.val (Params.B q2)))) => q1 (@Iff.mpr _ _
                                                                (@RTrop.le q4 q5 _) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q17 _) (@Tropic.Step.sign_cover q8 _ q75))) :); have q78 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                                                                (@Tropic.spot_intro q8 q19 7 _ 11 rfl rfl) (Classical.byContradiction q77) :); have q84 := (fun (q43 : ¬Tropic.Promo q8 true q10 q16) =>
                                                                have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q16 11 rfl rfl) q43 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7)) q78
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q79 :); (Tropic.Lin.finish q8 q19 true q10 true (Tropic.Pack.spot (Nat.pow 11 2))
                                                                (Tropic.spot_intro q8 q19 2 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q80) 0
                                                                (@Tropic.checked q8 q19 _ 11 rfl rfl) q82 :) :); have q85 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84) :); have q86 := (Tropic.Step.cmp_link _ q24 _ _ q85
                                                                (Tropic.Step.cmp_z _ _ _ _ q36) :); have q88 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q8 q19 2 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 0 q16 11 rfl rfl) q85
                                                                (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q8 q9) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
                                                                (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q42 q86 _ (Tropic.Mag.plus _ _ _ _ q87 _ q88) (@Tropic.checked q8 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :)
                                                              exact Classical.byContradiction q90)) b.amount_nonneg
  ht_v x := z.Q.ht_zero_sup (z.Q.ht_zero_inf b.syncU.ht (z.ht_v _)) b.syncL.ht
  ht_den := b.syncL.ht
  vx_desc h := by
    obtain ⟨d,k⟩ := z.vx_desc (b.pass h)
    have e := b.sends_vx h
    rw [k] at e
    have r := b.ax (b.slim h.left)
    have s := b.ax (b.slim h.right)
    obtain ⟨a,i⟩ := r.sends_wire s d (b.syncL.track _) (e.high r.frames s.frames)
    exact ⟨a,e.eq i rfl⟩
  vy₂_desc hp h := by
    obtain ⟨d,k⟩ := z.vy₂_desc hp (b.pass h)
    have e := b.sends_vy₂ hp h
    rw [k] at e
    have r := b.af₂ (b.slim h.left) hp
    have s := b.af₂ (b.slim h.right) hp
    obtain ⟨a,i⟩ := r.sends_wire s d (z.Q.red_carries _ _ _ _ (b.syncL.track _))
      (e.high r.frames s.frames)
    exact ⟨a,e.eq i rfl⟩
  slice_vy hp h := (b.slice (b.slim h.left) hp).2.mount
    (b.slice (b.slim h.right) hp).2 (b.sends_vy₂ hp h) (b.sends_vy hp h) (z.mount_slice hp (b.pass h))
  vx_radix {x y w m} hx hy hw p e l := by
    have d := b.near_eq e
    have i := b.width hx
    have j := b.width hy
    have k := b.width hw
    have dim {U} (h : Sync z U) :
        ((z.restrict U x).prod (z.restrict U y)).dim = (z.restrict U w).dim := by
      rw [Sub.dim_prod,h.dim_restrict i,h.dim_restrict j,h.dim_restrict k,← mul_add]
      congr 1
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := z.toSettings
       let q3 := q2.G
       let q4 := Scale.res q3 x
       let q5 := Scale.res q3 y
       let q6 := q4 + q5
       let q7 := Scale.res q3 w
       have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
       let q11 := Scale.v q3
       let q12 := Tropic.Step.one q10
       let q13 := q2.bar
       have q14 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.u) q13 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
       let q15 := Scale.v q2.r
       have q16 := Tropic.Step.cmp_link q10 q15 q13 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q14)
       have q17 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v (Params.d z.toParams)) q15) (Scale.v q2.h)) q11)
       have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
       let q19 := Scale.R.val q7
       let q20 := w - q19
       let q21 := Scale.R.val q4
       let q22 := Scale.R.val q5
       let q23 := Tropic.Op.sub q10 (q21 + q22) q19
       let q24 := x - q21
       let q25 := y - q22
       have q26 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5
                                              (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w))))
                                              (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x)))
         (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 3 q13 27 rfl rfl
       have q27 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5
                                              (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w))))
                                              (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x)))
         (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 1 q12 27 rfl rfl
       have q28 := Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q27 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q18)
       have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 1 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q16 _ q28
         (@Tropic.checked q10 _ _ 27 rfl rfl)
       have q30 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
       have q31 := @Iff.mp _ (¬Tropic.Cmp q10 q15 (Scale.v q2.h) q12) (@Iff.refl _) (And.left (And.right q30))
       have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q27)) _ (@Tropic.Mag.plus q10 _ _ _ (@Tropic.Mag.marked q10 _ _ _ _ (@Tropic.spot_intro q10 _ 5 _ 27 rfl rfl)
         (@Tropic.Mag.rightMark q10 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17))) _ (@Tropic.Mag.weak q10 _ _ _ _ _ (@Tropic.spot_intro q10 _ 4 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 5 _ 27 rfl rfl) (@Tropic.Step.cost_lb q10 _)
         (@Tropic.Step.cmp_z q10 q15 _ q12 q31) (@Tropic.Mag.twoMark q10 _)))
       have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q10 _ 4 _ 27 rfl rfl) q31 q16 _ q32 (@Tropic.checked q10 _ _ 27 rfl rfl)
       let q34 := Tropic.Step.two q10
       have q35 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5
                                              (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w))))
                                              (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x)))
         (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 6 q11 27 rfl rfl
       have q36 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5
                                              (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w))))
                                              (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x)))
         (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 7 (Tropic.Step.cost q10 q11) 27 rfl rfl
       have q37 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.h) q11 q12) (@Iff.refl _) (@And.right _ _ (And.right q30))
       have q38 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v (Params.d z.toParams)) q15) (Scale.v q2.h)) q11)
       have q39 := Tropic.Mag.weak _ _ _ q34 _ _ q35 _ _ q36 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q37) q38
       have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 _ _ q11 _ (@Tropic.spot_intro q10 _ 7 _ 27 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q11 q17)) _ q39
       have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q27)) _ q40
       have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q10 _ 6 q11 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q30))) q16 _ q41 (@Tropic.checked q10 _ _ 27 rfl rfl)
       have q43 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q33) q42
       have q45 := fun (q8 : ¬Tropic.Cmp q10 q11 w q12) => have q44 := (Tropic.Mag.joinOut _ _ _ _ q43 (@Tropic.Mag.forceOut q10 _ _ q11 q12 _ q27 w _ (@Tropic.spot_intro q10 _ 8 w 27 rfl rfl) q8 q16 _ (@Tropic.Mag.weak q10 _ _ _ w _
         (@Tropic.spot_intro q10 _ 8 w 27 rfl rfl) q12 _ q27 (@And.right _ _ k) (@Tropic.Step.cmp_z q10 q11 w q12 q8) (@Tropic.Mag.leftMark q10 _ _ q15 q18)) (@Tropic.checked q10 _ _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q44 :)
       have q46 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 w) (Classical.byContradiction q45)
       have q47 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q20) (@Iff.refl _) q46
       have q49 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5
                                              (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w))))
                                              (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x)))
         (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 9 q21 27 rfl rfl
       have q50 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5
                                              (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w))))
                                              (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x)))
         (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 10 q22 27 rfl rfl
       have q51 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5
                                              (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w))))
                                              (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x)))
         (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 11 (q21 + q22) 27 rfl rfl
       have q52 := Tropic.Lin.radd _ _ _ _ q49 _ _ q50 _ _ q51 (@Eq.refl (Hy ℝ) (q21 + q22))
       have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 _ q23 _ (@Tropic.spot_intro q10 _ 2 q23 27 rfl rfl) q19 _ (@Tropic.spot_intro q10 _ 12 q19 27 rfl rfl) _ _ q51 (@Tropic.Op.subRow q10 _ q19)) _ (@Tropic.Lin.radd q10 _ x _
         (@Tropic.spot_intro q10 _ 13 x 27 rfl rfl) y _ (@Tropic.spot_intro q10 _ 14 y 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 15 _ 27 rfl rfl) rfl)
       have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q52) _ q53
       have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 16 _ 27 rfl rfl) w _ (@Tropic.spot_intro q10 _ 8 w 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 15 _ 27 rfl rfl)
         (@Tropic.Op.subRow q10 _ w))) _ (@Tropic.Lin.radd q10 _ q24 _ (@Tropic.spot_intro q10 _ 17 q24 27 rfl rfl) q21 _ q49 x _ (@Tropic.spot_intro q10 _ 13 x 27 rfl rfl) (@Tropic.Op.subRow q10 x q21))
       have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 _ q25 _ (@Tropic.spot_intro q10 _ 18 q25 27 rfl rfl) q22 _ q50 y _ (@Tropic.spot_intro q10 _ 14 y 27 rfl rfl) (@Tropic.Op.subRow q10 y q22)) _ (@Tropic.Lin.rzNeg q10 _ _
         (@Tropic.Lin.radd q10 _ q20 _ (@Tropic.spot_intro q10 _ 0 q20 27 rfl rfl) q19 _ (@Tropic.spot_intro q10 _ 12 q19 27 rfl rfl) w _ (@Tropic.spot_intro q10 _ 8 w 27 rfl rfl) (@Tropic.Op.subRow q10 w q19)))
       have q57 := Tropic.Lin.rzPlus _ _ _ q54 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q56)
       let q64 := Scale.R.val q6
       have q74 := @Iff.mp _ (¬Tropic.Cmp q10 q34 q11 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
       have q75 := Tropic.checked q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5
                                           (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w))))
                                           (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x))) (Tropic.fork q10 15
         (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))) 27 rfl rfl
       have q77 := fun (q69 : Tropic.Cmp q10 q34 (Tropic.Step.cost q10 q11) q12) => have q70 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q34 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q27))) _
         (@Tropic.Mag.weak q10 _ q34 q34 _ _ q36 q12 _ q27 q69 (@Tropic.Step.cmp_link q10 q34 q11 _ (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q37)) (@Tropic.Mag.rootMark q10 q34)) :);
         have q71 := (Tropic.Mag.forceMark _ _ _ _ _ q36 _ q70 (@Tropic.checked q10 _ _ 27 rfl rfl) :); have q72 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q36 q71) _ (@Tropic.Mag.weak q10 _ q34 q34 q11 _ q35 _ _ q36
         (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q37) (@Tropic.Mag.rootMark q10 q34)) :); have q73 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q34 _ (@Tropic.Mag.ofOne q10 _ _ q27)) _ q72 :);
         have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q35 q74 q16 _ q73 q75 :); (Tropic.Mag.finish _ _ q76 :)
       have q78 := Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q37)
       have q79 := Tropic.Mag.weak _ _ _ q34 _ _ q36 _ _ q35 (Tropic.Step.cost_ub _ _ q77) q78 (Tropic.Mag.twoMark q10 (Scale.v q2.sharp))
       have q80 := Tropic.Mag.plus _ _ _ _ q79 _ (@Tropic.Mag.weak q10 _ _ _ q11 _ q35 q12 _ q27 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q37) (@Tropic.Mag.rootMark q10 _))
       have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q27))) _ q80
       have q82 := Tropic.Mag.forceMark _ _ _ _ _ q36 _ q81 (@Tropic.checked q10 _ _ 27 rfl rfl)
       have q87 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5
                                              (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w))))
                                              (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x)))
         (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 16 (x + y - w) 27 rfl rfl
       have q92 := fun (q90 : ¬Tropic.Cmp q10 q11 x q12) => have q91 := (Tropic.Mag.joinOut _ _ _ _ q43 (@Tropic.Mag.forceOut q10 _ _ q11 q12 _ q27 x _ (@Tropic.spot_intro q10 _ 13 x 27 rfl rfl) q90 q16 _ (@Tropic.Mag.weak q10 _ _ _ x _
         (@Tropic.spot_intro q10 _ 13 x 27 rfl rfl) q12 _ q27 (@And.right _ _ i) (@Tropic.Step.cmp_z q10 q11 x q12 q90) (@Tropic.Mag.leftMark q10 _ _ q15 q18)) (@Tropic.checked q10 _ _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q91 :)
       have q93 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q92)
       have q94 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q24) (@Iff.refl _) q93
       have q97 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5
                                              (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w))))
                                              (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x)))
         (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 17 q24 27 rfl rfl
       have q101 := fun (q99 : ¬Tropic.Cmp q10 q11 y q12) => have q100 := (Tropic.Mag.joinOut _ _ _ _ q43 (@Tropic.Mag.forceOut q10 _ _ q11 q12 _ q27 y _ (@Tropic.spot_intro q10 _ 14 y 27 rfl rfl) q99 q16 _ (@Tropic.Mag.weak q10 _ _ _ y _
         (@Tropic.spot_intro q10 _ 14 y 27 rfl rfl) q12 _ q27 (@And.right _ _ j) (@Tropic.Step.cmp_z q10 q11 y q12 q99) (@Tropic.Mag.leftMark q10 _ _ q15 q18)) (@Tropic.checked q10 _ _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q100 :)
       have q102 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 y) (Classical.byContradiction q101)
       have q103 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q25) (@Iff.refl _) q102
       have q106 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5
                                               (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w))))
                                               (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x)))
         (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 18 q25 27 rfl rfl
       have q108 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5
                                               (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w))))
                                               (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x)))
         (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 0 q20 27 rfl rfl
       have q116 := fun (q1 : ¬q6 = q7) => have q61 := (fun (q59 : Tropic.Good q10 false false q23) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q6 q7) (@Iff.mpr _ _ (@Tropic.Op.eqSub q10 _ q19) q59)) :); have q65 := (fun (q63 : q64 = q19) => q1
         (@Iff.mpr _ _ (@RTrop.eq q3 q6 q7) q63) :); have q66 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q6 q7) (Iff.mpr (@Iff.refl _) q65) :); have q68 := (fun (q62 : ¬Tropic.Cmp q10 q11 q12 q23) => @Iff.mp _ (¬¬Grow q11 1 (q64 - q19))
         (@Iff.refl _) q66 (@Iff.mpr _ _ (@Iff.refl _) q62) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q10 _ 2 q23 27 rfl rfl) (Classical.byContradiction q68) q16 q82 :); have q86 := (fun
         (q58 : Tropic.Cmp q10 q34 q23 (x + y - w)) => have q84 := (Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.weak q10 _ _ q34 q23 _ (@Tropic.spot_intro q10 _ 2 q23 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 16 _ 27 rfl rfl) q58 q61
         (Tropic.Mag.twoMark q10 (Scale.v q2.sharp))) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 16 _ 27 rfl rfl) _ _ q27 (@Iff.mp _ _ (@Iff.refl _) d) (Tropic.Step.cmp_link _ _ _ _ q58 q61) _ q84
         (@Tropic.checked q10 _ _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :) :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q23 _ q57) (Tropic.Pack.spot (Nat.pow 27 16))
         (Tropic.Lin.ofSmall _ _ false _ false _ _ q87 q86) :); have q96 := (fun (q89 : Tropic.Cmp q10 q34 q23 q24) => have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 17 q24 27 rfl rfl) _ _ q27 q94
         (Tropic.Step.cmp_link _ _ _ _ q89 q61) _ (@Tropic.Mag.plus q10 _ q11 _ (@Tropic.Mag.weak q10 _ q11 q11 q12 _ q27 q23 _ (@Tropic.spot_intro q10 _ 2 q23 27 rfl rfl) (Classical.byContradiction q68) q16
         (@Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 _ q11 q34 q23 _ (@Tropic.spot_intro q10 _ 2 q23 27 rfl rfl) q24 _ (@Tropic.spot_intro q10 _ 17 q24 27 rfl rfl) q89 q61 (@Tropic.Mag.twoMark q10 q11)))
         (@Tropic.checked q10 _ _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q95 :) :); have q105 := (fun (q98 : Tropic.Cmp q10 q34 q23 q25) => have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (@Tropic.spot_intro q10 _ 18 q25 27 rfl rfl) _ _ q27 q103 (Tropic.Step.cmp_link _ _ _ _ q98 q61) _ (@Tropic.Mag.plus q10 _ q11 _ (@Tropic.Mag.weak q10 _ q11 q11 q12 _ q27 q23 _ (@Tropic.spot_intro q10 _ 2 q23 27 rfl rfl)
         (Classical.byContradiction q68) q16 (@Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 _ q11 q34 q23 _ (@Tropic.spot_intro q10 _ 2 q23 27 rfl rfl) q25 _ (@Tropic.spot_intro q10 _ 18 q25 27 rfl rfl) q98 q61
         (@Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 _ _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :) :); have q107 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q106 q105 :); have q113 := (fun
         (q48 : ¬Tropic.Cmp q10 q34 q23 q20) => have q109 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q108 q48 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) q107 (Tropic.Pack.spot
         (Nat.pow 27 0)) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q97 q96) _ q110 :); (Tropic.Lin.finish q10
         ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h =>
              Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => w)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
         (fun h => q21) fun h => q22) (Tropic.fork q10 11 (fun h => q21 + q22) (Tropic.fork q10 12 (fun h => q19) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => y) fun h => x + y) (Tropic.fork q10 16 (fun h => x + y - w)
         (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) false q23 false (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro q10 _ 2 q23 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot
         (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot
         (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 27 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))))) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q111) 0
         (@Tropic.checked q10 _ _ 27 rfl rfl) q61 :) :); have q114 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q61 :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _
         (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q47 q114 _ (@Tropic.Mag.plus q10 _ q11 _ (@Tropic.Mag.weak q10 _ q11 q11 q12 _ q27 q23 _ (@Tropic.spot_intro q10 _ 2 q23 27 rfl rfl) (Classical.byContradiction q68) q16
         (@Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 _ q11 q34 q23 _ (@Tropic.spot_intro q10 _ 2 q23 27 rfl rfl) q20 _ q108 (Classical.byContradiction q113) q61 (@Tropic.Mag.twoMark q10 q11)))
         (@Tropic.checked q10 _ _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :)
       exact Classical.byContradiction q116)
    exact ((b.sends_vx ⟨hx,hw,b.paper.ok_one,by (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1
                                                 let q2 := Scale.v (paper b).sharp
                                                 let q3 := x + Params.ht (paper b).toParams 1
                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                 let q6 := q3 - w
                                                 let q7 := max q6 0
                                                 let q8 := Tropic.Op.sub q5 q7 q6
                                                 let q9 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
                                                 let q10 := x + y - w
                                                 let q11 := Tropic.Step.one q5
                                                 let q12 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => x) (Tropic.fork q5 1 (fun h => Params.ht (paper b).toParams 1) fun h => q3))
                                                                                    (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => w) fun h => q8))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q7) (Tropic.fork q5 7 (fun h =>
                                                   q9) fun h => Tropic.Step.zero q5)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => y) fun h => x + y) (Tropic.fork q5 11 (fun h => q10) fun h => q11))) }
                                                 have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q6 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 w 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q3 25 rfl rfl)
                                                   (Tropic.Op.subRow q5 q3 w)
                                                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q6 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 q7 25 rfl rfl)
                                                   (Tropic.Op.subRow q5 q7 q6)
                                                 have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                 have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 0 x 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 1 _ 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q3 25 rfl rfl) rfl
                                                 have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 w 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 10 (x + y) 25 rfl rfl)
                                                   (Tropic.Op.subRow q5 (x + y) w)
                                                 have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 x _ (Tropic.spot_intro q5 q12 0 x 25 rfl rfl) y _ (@Tropic.spot_intro q5 q12 9 y 25 rfl rfl) _ _
                                                   (@Tropic.spot_intro q5 q12 10 _ 25 rfl rfl) rfl)) _ q17
                                                 have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q9 _ (@Tropic.spot_intro q5 q12 7 q9 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 8 _ 25 rfl rfl) q7 _
                                                   (Tropic.spot_intro q5 q12 6 q7 25 rfl rfl) (@Tropic.Op.subRow q5 q7 _))) _ q18
                                                 have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q15) _ q19
                                                 have q21 := Tropic.spot_intro q5 q12 8 (Tropic.Step.zero q5) 25 rfl rfl
                                                 have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                                 have q23 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q21 (Tropic.Step.of_zero _ _ false q22)
                                                 have q24 := Tropic.spot_intro q5 q12 1 (Params.ht (paper b).toParams 1) 25 rfl rfl
                                                 have q25 := Tropic.Step.of_zero q5 (Params.ht (paper b).toParams 1) true (@Params.ht_one _)
                                                 have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q25)
                                                 have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q20) _ q26
                                                 have q29 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q9 _ (@Tropic.spot_intro q5 q12 7 q9 25 rfl rfl) _ _ q21 q7 _
                                                   (Tropic.spot_intro q5 q12 6 q7 25 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
                                                 let q35 := z.toSettings
                                                 let q36 := q35.bar
                                                 have q37 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q35.u) q36 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps _)))
                                                 have q38 := Tropic.Step.cmp_link q5 (Scale.v q35.r) q36 q11 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                 have q44 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q5 q12 9 y 25 rfl rfl) (@And.left _ _ j)
                                                 let q49 := Tropic.Step.two q5
                                                 have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.rzNeg q5 q12 _ q16) _ q13) _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.rzNeg q5 q12 _ q14) _
                                                   (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 x _ (Tropic.spot_intro q5 q12 0 x 25 rfl rfl) y _ (Tropic.spot_intro q5 q12 9 y 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 10
                                                   (x + y) 25 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q5 q12 _ q17)))
                                                 have q51 := Tropic.Lin.ofGood _ _ false q7 false _ _ q24 (@Params.ht_one _)
                                                 have q52 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q50) (Tropic.Pack.spot (Nat.pow 25 1)) q51
                                                 have q61 := Tropic.Lin.ofGood _ _ true y false _ _ (Tropic.spot_intro q5 q12 7 q9 25 rfl rfl) (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5))
                                                 have q65 := Tropic.Lin.ofGood _ _ _ y _ _ _ q21 (Tropic.Step.of_zero _ _ false q22)
                                                 have q66 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (@Tropic.Lin.ofGood q5 q12 _ y _ _ _ q24 q25)
                                                 have q67 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ y _ q20) _ q66
                                                 have q98 := fun (q1 : ¬AlmostLE q2 q3 w) => have q34 := (fun (q33 : ¬Tropic.Cmp q5 q2 q11 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q34) q38 :); have q41 := (fun (q28 : ¬Tropic.Good q5 false false q8) => have q30 := (Tropic.Op.maxComp q5 q6 (Tropic.Step.zero q5) q28 :);
                                                   have q31 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q12 7 q9 25 rfl rfl) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8))
                                                   (Tropic.Lin.ofGood _ _ false q7 false _ _ q21 rfl) (Tropic.Pack.spot (Nat.pow 25 7)) q31 :); (Tropic.Lin.finish q5 q12 false q7 false (Tropic.Pack.spot (Nat.pow 25 6))
                                                   (Tropic.spot_intro q5 q12 6 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0
                                                   (@Tropic.checked q5 q12 _ 25 rfl rfl) q39 :) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                                   (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl) q42 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 12 q11 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 q7 25 rfl rfl)
                                                   (Classical.byContradiction q34) q38 (Tropic.Mag.rootMark q5 q2) :); have q55 := (fun (q53 : Tropic.Cmp q5 q49 q7 q8) => Tropic.Step.cmp_link _ _ _ _ q53 q39
                                                   (Classical.byContradiction q41) :); have q56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl) q55 :); have q60 := (Tropic.Lin.ofGood _ _ _ y _ _ _
                                                   (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl) q42 :); have q85 := (fun (q46 : ¬Tropic.Good q5 false false q10) => have q76 := (fun (q57 : Tropic.Cmp q5 q49 q7 y) =>
                                                   have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 6 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 9 y 25 rfl rfl) q57 q39 (Tropic.Mag.twoMark q5 q2) :); have q70 := (fun
                                                   (q68 : Tropic.Good q5 true true y) => Tropic.Step.cmp_link _ _ _ _ q57 q39 (Tropic.Step.sign_zero q5 y (@And.left _ _ j) q68) :); have q72 := (fun (q59 : ¬Tropic.Cmp q5 q49 y q10) =>
                                                   have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) q59 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 7)) q61
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q60 _ q63 :);
                                                   (Tropic.Lin.finish q5 q12 true y true (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q5 q12 9 y 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q64) 0
                                                   (@Tropic.checked q5 q12 _ 25 rfl rfl) q70 :) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 9 y 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl)
                                                   (Classical.byContradiction q72) (Tropic.Step.cmp_link _ _ _ _ q57 q39) (Tropic.Mag.twoMark q5 q2) :); have q74 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q58 _ q73) :);
                                                   have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 12 q11 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) q46 _ q74
                                                   (@Tropic.checked q5 q12 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q12 9 y 25 rfl rfl) q76 :);
                                                   have q82 := (fun (q48 : ¬Tropic.Cmp q5 q49 q7 q10) => have q78 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) q48 :);
                                                   have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q77 (Tropic.Pack.spot (Nat.pow 25 11)) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 25 5)) q56 _ q79 :); (Tropic.Lin.finish q5 q12 false q7 false (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q5 q12 6 q7 25 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 9)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))))) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q80) 0 (@Tropic.checked q5 q12 _ 25 rfl rfl) q39 :) :);
                                                   have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 6 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) (Classical.byContradiction q82) q39
                                                   (Tropic.Mag.twoMark q5 q2) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 12 q11 25 rfl rfl) (@Iff.mp _ _
                                                   (@Iff.refl _) e) q46 _ (Tropic.Mag.plus _ _ _ _ q47 _ q83) (@Tropic.checked q5 q12 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q86 := (Tropic.Step.of_zero q5 q10 true
                                                   (Classical.byContradiction q85) :); have q87 := (fun (q45 : Tropic.Promo q5 true q9 q10) => Tropic.Step.promo_sign _ _ _ _ q45 q86 :); have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                   (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q88 :);
                                                   have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q43 _ q89 :); have q96 := (fun (q91 : Tropic.Good q5 true true q9) =>
                                                   have q92 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5)) q91 :); have q93 := (Tropic.Lin.ofGood _ _ false q7 false _ _
                                                   (Tropic.spot_intro q5 q12 7 q9 25 rfl rfl) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q21 rfl)
                                                   (Tropic.Pack.spot (Nat.pow 25 7)) q93 :); (Tropic.Lin.finish q5 q12 false q7 false (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q5 q12 6 q7 25 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q94) 0 (@Tropic.checked q5 q12 _ 25 rfl rfl) q39 :) :);
                                                   (Tropic.Lin.finish q5 q12 true q9 true (Tropic.Pack.spot (Nat.pow 25 7)) (@Tropic.spot_intro _ _ 7 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))) (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))))
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q90) 0
                                                      (@Tropic.checked q5 q12 _ 25 rfl rfl) q96 :)
                                                 exact Classical.byContradiction q98)⟩).copair
      (b.sends_vx ⟨hy,hw,b.paper.ok_natMat m,by (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1
                                                 let q2 := (paper b).toParams
                                                 let q3 := Scale.v q2.sharp
                                                 let q4 := y + Params.ht q2 (Params.natMat q2 m)
                                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                 let q8 := q4 - w
                                                 let q9 := max q8 0
                                                 let q10 := Tropic.Op.sub q7 q9 (Tropic.Step.zero q7)
                                                 let q11 := Tropic.Step.one q7
                                                 let q12 : (Tropic.Basis q7) := { base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Params.logSize q2 m - x) fun h => q11) (Tropic.fork q7 2
                                                                                    (fun h => q9) fun h => q10)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => y) fun h => Params.ht q2 (Params.natMat q2 m)) (Tropic.fork q7 6 (fun h => q4)
                                                                                    fun h => q8))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => w) fun h => Tropic.Op.sub q7 q9 q8) (Tropic.fork q7 10 (fun h =>
                                                   Tropic.Step.zero q7) fun h => x)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => x + y) fun h => x + y - w) (Tropic.fork q7 14 (fun h => hlog (hnatCast m) / hnatCast q2.n) fun h =>
                                                   Tropic.Op.sub q7 (Params.ht q2 (Params.natMat q2 m)) (hlog (hnatCast m) / hnatCast q2.n)))) }
                                                 have q13 := Tropic.spot_intro q7 q12 5 (Params.ht q2 (Params.natMat q2 m)) 31 rfl rfl
                                                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 4 y 31 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q7 q12 6 q4 31 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)
                                                 have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 7 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q12 8 w 31 rfl rfl) _ _ (Tropic.spot_intro q7 q12 6 q4 31 rfl rfl)
                                                   (Tropic.Op.subRow q7 q4 w)
                                                 have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                 have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 9 _ 31 rfl rfl) q8 _ (Tropic.spot_intro q7 q12 7 q8 31 rfl rfl) q9 _
                                                   (@Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (@Tropic.Op.subRow q7 q9 q8)) _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q10 _ (@Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) _ _
                                                   (@Tropic.spot_intro q7 q12 10 _ 31 rfl rfl) q9 _ (@Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (@Tropic.Op.subRow q7 q9 _)))
                                                 have q18 := Tropic.spot_intro q7 q12 13 (x + y - w) 31 rfl rfl
                                                 have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro q7 q12 8 w 31 rfl rfl) _ _ (Tropic.spot_intro q7 q12 12 (x + y) 31 rfl rfl) (Tropic.Op.subRow q7 (x + y) w)
                                                 have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 x _ (@Tropic.spot_intro q7 q12 11 x 31 rfl rfl) y _ (Tropic.spot_intro q7 q12 4 y 31 rfl rfl) _ _
                                                   (@Tropic.spot_intro q7 q12 12 _ 31 rfl rfl) rfl)) _ q19
                                                 have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (@Tropic.Lin.rzPlus q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 0 _ 31 rfl rfl) x _
                                                   (@Tropic.spot_intro q7 q12 11 x 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 14 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ x)) _ (@Tropic.Lin.radd q7 q12 _ _
                                                   (@Tropic.spot_intro q7 q12 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 14 _ 31 rfl rfl) _ _ q13 (@Tropic.Op.subRow q7 _ _)))
                                                 have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17) _ q21
                                                 have q23 := Tropic.spot_intro q7 q12 10 (Tropic.Step.zero q7) 31 rfl rfl
                                                 have q24 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                                 have q25 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q23 (Tropic.Step.of_zero _ _ false q24)
                                                 have q27 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q10 _ (@Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) _ _ q23 q9 _
                                                   (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (@Tropic.Op.subRow q7 q9 _)))
                                                 let q33 := z.toSettings
                                                 let q34 := q33.bar
                                                 have q35 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q33.u) q34 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps _)))
                                                 have q36 := Tropic.Step.cmp_link q7 (Scale.v q33.r) q34 q11 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                 let q48 := Tropic.Step.two q7
                                                 have q63 := Tropic.spot_intro q7 q12 15 (Tropic.Op.sub q7 (Params.ht q2 (Params.natMat q2 m)) (hlog (hnatCast m) / hnatCast q2.n)) 31 rfl rfl
                                                 have q64 := @Iff.mp (Params.ht q2 (Params.natMat q2 m) ≤ Params.logSize q2 m) (Tropic.Good q7 true true (Tropic.Op.sub q7 (Params.ht q2 (Params.natMat q2 m)) (hlog
                                                   (hnatCast m) / hnatCast q2.n))) (@Tropic.Op.leSub q7 _ _) (Params.ht_natMat q2 m)
                                                 have q77 := Tropic.spot_intro q7 q12 0 (Params.logSize q2 m - x) 31 rfl rfl
                                                 have q78 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q11 (Params.logSize q2 m - x)) (@Iff.refl _) l
                                                 have q79 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) 31 rfl rfl
                                                 have q81 := fun (q1 : ¬AlmostLE q3 q4 w) => have q32 := (fun (q31 : ¬Tropic.Cmp q7 q3 q11 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q32) q36 :); have q39 := (fun (q26 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) => have q28 := (Tropic.Op.maxComp q7 q8 (Tropic.Step.zero q7) q26 :);
                                                   have q29 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10))
                                                   (Tropic.Lin.ofGood _ _ false q9 false _ _ q23 rfl) (Tropic.Pack.spot (Nat.pow 31 3)) q29 :); (Tropic.Lin.finish q7 q12 false q9 false (Tropic.Pack.spot (Nat.pow 31 2))
                                                   (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) 0
                                                   (@Tropic.checked q7 q12 _ 31 rfl rfl) q37 :) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                                                   (@Tropic.spot_intro q7 q12 9 _ 31 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q41 :);
                                                   have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q22) _ q42 :); have q47 := (fun (q45 : Tropic.Good q7 false false q10) => Tropic.Lin.finish q7 q12 false q9 false
                                                   (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                                                   (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))))
                                                   (@Tropic.Lin.plus q7 q12 _ q9 _ q27 _ (@Tropic.Lin.plus q7 q12 _ q9 _ (Tropic.Lin.ofGood _ _ false q9 false _ _ q23 rfl) _ (@Tropic.Lin.ofGood q7 q12 _ q9 _ q10 _
                                                   (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) q45))) 0 (@Tropic.checked q7 q12 _ 31 rfl rfl) q37 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 1 q11 31 rfl rfl) _ _
                                                   (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (Classical.byContradiction q32) q36 (Tropic.Mag.rootMark q7 q3) :); have q57 := (fun (q52 : ¬Tropic.Cmp q7 q48 q9 q10) =>
                                                   have q53 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 31 10))) (Tropic.Lin.ofGood _ _ false q9 true _ _ q23 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q7 q12 _ q9 _ (@Tropic.Lin.radd q7 q12 q10 _ (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) _ _ q23 q9 _ (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl)
                                                   (@Tropic.Op.subRow q7 q9 _))) _ q54 :); (Tropic.Lin.finish q7 q12 false q9 true (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) q55 0 (@Tropic.checked q7 q12 _ 31 rfl rfl) q37 :) :);
                                                   have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) (Classical.byContradiction q57) q37
                                                   (Tropic.Mag.twoMark q7 q3) :); have q61 := (fun (q44 : Tropic.Promo q7 true q10 (x + y - w)) => have q49 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q44) q47 :);
                                                   have q51 := (Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) _ _ q18 (Tropic.Step.promo_cmp _ _ _ _ q44) q47 (Tropic.Mag.twoMark q7 q3) :);
                                                   have q59 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q51 _ q58) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q7 q12 1 q11 31 rfl rfl)
                                                   (@Iff.mp _ _ (@Iff.refl _) e) q49 _ q59 (@Tropic.checked q7 q12 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q72 := (fun (q67 : Tropic.Good q7 true true q10) =>
                                                   have q68 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q7 q8 (Tropic.Step.zero q7)) q67 :); have q69 := (Tropic.Lin.ofGood _ _ false q9 false _ _
                                                   (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q23 rfl)
                                                   (Tropic.Pack.spot (Nat.pow 31 3)) q69 :); (Tropic.Lin.finish q7 q12 false q9 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q70) 0 (@Tropic.checked q7 q12 _ 31 rfl rfl) q37 :) :);
                                                   have q74 := (fun (q5 : ¬Tropic.Promo q7 true q10 (Params.logSize q2 m - x)) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q12 0 _ 31 rfl rfl) q5 :);
                                                   have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))
                                                   (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q63 q64) :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))
                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q61) _ q65 :); (Tropic.Lin.finish q7 q12 true q10 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q7 _ 3 q10 31 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 7)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11))
                                                   (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot
                                                   (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot
                                                   (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 14)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q43 _ q66) 0 (@Tropic.checked q7 q12 _ 31 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :);
                                                   have q76 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q7 q12 q3 _ (@Tropic.Mag.weak q7 q12 q3 q48 q10 _ (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) _ _
                                                   (@Tropic.spot_intro q7 q12 0 _ 31 rfl rfl) q75 q47 (Tropic.Mag.twoMark q7 q3)) _ q58) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ q77 _ _
                                                   (Tropic.spot_intro q7 q12 1 q11 31 rfl rfl) q78 (Tropic.Step.cmp_link _ q48 _ _ q75 q47) _ q76 q79 :); (Tropic.Mag.finish _ _ q80 :)
                                                 exact Classical.byContradiction q81)⟩)).bij
      ((b.fx (b.slim hx)).prod (b.fx (b.slim hy))) (b.fx (b.slim hw))
      (z.vx_radix i j k p d (b.near_eq l)).1 (dim b.syncL) (dim b.syncU)

end Span

end OAI.NumberTheory.RankCircuits.Square
