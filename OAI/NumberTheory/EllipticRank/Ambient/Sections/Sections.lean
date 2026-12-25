-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.LastSeat
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.SectionSeal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open NSA Growth HX ScaleSeq
open Gate Gems FQ
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run)

variable [PrismAPI] [z.toPlayhouse.OffBook]

omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma widthClamp (x : ℝˢ) :
    0 ≤ min z.bar (max 0 x) ∧ min z.bar (max 0 x) ≤ z.cfg.bar := by
  change 0 ≤ min z.cfg.bar (max 0 x) ∧ min z.cfg.bar (max 0 x) ≤ z.cfg.bar
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (cfg z).bar
   let q3 := min q2 (max 0 x)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   have q6 := Tropic.Op.subRow q5 (max 0 x) (Tropic.Step.zero q5)
   let q7 := Tropic.Op.sub q5 q3 q2
   let q8 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (max 0 x) (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5) (Tropic.fork q5 2 (fun h => max 0 x)
                                     fun h => Tropic.Op.sub q5 (max 0 x) q3)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q3) fun h => Tropic.Op.sub q5 q2 q3) (Tropic.fork q5 6 (fun h => q2) fun h => q7)) }
   have q9 := Tropic.spot_intro q5 q8 0 (Tropic.Op.sub q5 (max 0 x) (Tropic.Step.zero q5)) 11 rfl rfl
   have q10 := Tropic.spot_intro q5 q8 1 (Tropic.Step.zero q5) 11 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ (Tropic.spot_intro q5 q8 2 (max 0 x) 11 rfl rfl) q6
   have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q8 3 _ 11 rfl rfl) _ _ (Tropic.spot_intro q5 q8 4 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q8 2 (max 0 x) 11 rfl rfl) (Tropic.Op.subRow q5 (max 0 x) q3)
   have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
   have q14 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
   have q15 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ q10 (Tropic.Step.of_zero _ _ false q14)
   have q16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q13) (Tropic.Pack.spot (Nat.pow 11 1)) q15
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 5 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q5 q8 4 q3 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q8 6 q2 11 rfl rfl)
     (@Tropic.Op.subRow q5 q2 q3))) _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 q7 _ (Tropic.spot_intro q5 q8 7 q7 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q8 6 q2 11 rfl rfl) q3 _ (Tropic.spot_intro q5 q8 4 q3 11 rfl rfl)
     (@Tropic.Op.subRow q5 q3 q2)))
   have q21 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q5 q8 5 _ 11 rfl rfl) (Tropic.Op.minX q5 q2 (max 0 x))
   have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q20) (Tropic.Pack.spot (Nat.pow 11 5)) q21
   have q24 := fun (q19 : ¬Tropic.Good q5 true true q7) => Tropic.Lin.finish q5 q8 true q7 true (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q5 q8 7 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.spot (Nat.pow 11 5))) q22 0 (@Tropic.checked q5 q8 _ 11 rfl rfl) q19
   have q25 := @Iff.mpr _ (Tropic.Good q5 true true q7) (Tropic.Op.leSub q5 q3 q2) (Classical.byContradiction q24)
   have q31 := And.right (And.right (Settings.gaps ((cfg z).toSettings)))
   have q32 := @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (And.left q31)
   have q35 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (cfg z).u) q2 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
   have q39 := Tropic.Lin.ofGood _ _ true q3 false _ _ q9 (Tropic.Op.maxX q5 (Tropic.Step.zero q5) x)
   have q41 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.spot
     (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1))) 11 rfl rfl
   have q43 := fun (q1 : ¬(0 ≤ q3 ∧ q3 ≤ q2)) => have q26 := (fun (q18 : Tropic.Good q5 true false q3) => q1 (@And.intro (0 ≤ q3) _ q18 q25) :); have q27 := (Tropic.Lin.ofGood _ _ true q2 true _ _ (Tropic.spot_intro q5 q8 4 q3 11 rfl rfl)
     (Tropic.Step.sign_cover _ _ q26) :); have q34 := (fun (q17 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (Tropic.Op.sub q5 q2 q3)) => have q28 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q8 5 _ 11 rfl rfl) q17 :);
     have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q8 _ q2 _
     (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 5 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q5 q8 4 q3 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q8 6 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q3))) _ q29 :);
     (Tropic.Lin.finish q5 q8 true q2 true (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro q5 q8 6 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
     (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q30 0
     (@Tropic.checked q5 q8 _ 11 rfl rfl) q32 :) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) :); have q37 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q5 q2
     (max 0 x) q36) :); have q38 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q5 q8 3 _ 11 rfl rfl) q37 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 0)) q39 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 3))) q38 :); (Tropic.Lin.finish q5 q8 true q3 false (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q8 4 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q40) 0 q41 q26 :)
   exact Classical.byContradiction q43)

/-- Install full strip package using axis results. -/
lemma hem_bound : Hem.Bound z.sheets where
  unit_nonneg := z.unit_pos.le
  bound x := by
    change (z.axis _).dim ≤ z.base.unit * z.G.res z.cfg.bar
    rw [z.axis_dim (z.strip_fits (z.widthClamp x))]
    exact mul_le_mul_of_nonneg_left (by
      change z.cfg.G.res (min z.cfg.bar (max 0 x)) ≤ z.cfg.G.res z.cfg.bar
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := (cfg z).toSettings
       let q3 := q2.G
       let q4 := q2.bar
       let q5 := min q4 (max 0 x)
       let q6 := Scale.res q3 q5
       let q7 := Scale.res q3 q4
       have q8 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
       have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
       let q11 := Tropic.Step.one q10
       have q12 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 200000000) (Q 300000000) q11) (@Iff.refl _) (Q_gap q8)
       have q13 := Tropic.Step.cmp_link q10 (Scale.v q2.r) (Q 300000000) q11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
       let q14 := Scale.v q3
       let q15 := Scale.R.val q7
       let q16 := q4 - q15
       let q17 := Scale.R.val q6
       let q18 := Tropic.Op.sub q10 q17 q15
       let q19 := q5 - q17
       let q20 : (Tropic.Basis q10) := { base := 17, env := Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q11) fun h => Scale.v q2.h) (Tropic.fork q10 2 (fun h => Tropic.Step.cost q10 (Scale.v q2.h))
                                           fun h => q14)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Tropic.Step.cost q10 q14) fun h => q4) (Tropic.fork q10 6 (fun h => q16) fun h => q18))) (Tropic.fork q10 11 (Tropic.fork q10 9
         (Tropic.fork q10 8 (fun h => q15) fun h => q17) (Tropic.fork q10 10 (fun h => Tropic.Op.sub q10 q4 q5) fun h => q5)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q19) fun h => Tropic.Op.sub q10 (max 0 x)
         (Tropic.Step.zero q10)) (Tropic.fork q10 14 (fun h => Tropic.Step.zero q10) (Tropic.fork q10 15 (fun h => max 0 x) fun h => Tropic.Op.sub q10 (max 0 x) q5)))) }
       have q21 := Tropic.spot_intro q10 q20 2 (Tropic.Step.cost q10 (Scale.v q2.h)) 17 rfl rfl
       have q22 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v q2.r) (Scale.v q2.h)) q14)
       have q23 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
       have q24 := Tropic.spot_intro q10 q20 1 (Scale.v q2.h) 17 rfl rfl
       have q25 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.r) (Scale.v q2.h) q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
       let q26 := Tropic.Step.two q10
       have q27 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v q2.r) (Scale.v q2.h)) q14)
       have q28 := Tropic.Mag.weak _ _ _ q26 _ _ q24 _ _ q21 (Tropic.Step.cost_lb q10 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q25) q27
       have q29 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q21 q23) _ q28
       have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ (@Tropic.spot_intro q10 _ 0 q11 17 rfl rfl))) _ q29
       have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q13 _ q30
         (@Tropic.checked q10 q20 _ 17 rfl rfl)
       have q32 := @Iff.mp _ (¬Tropic.Cmp q10 q26 q14 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q2))
       have q33 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q10 q20 3 q14 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 4 _ 17 rfl rfl) (Tropic.Step.cost_lb q10 q14) (Tropic.Step.cmp_z _ _ _ _ q32) q27
       have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q20 _ q14 _ (@Tropic.spot_intro q10 q20 4 _ 17 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q14 q22)) _ q33
       have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q20 _ _ (@Tropic.Mag.ofOne q10 q20 _ (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl))) _ q34
       have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 3 q14 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q13 _ q35
         (@Tropic.checked q10 q20 _ 17 rfl rfl)
       have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q20 6 q16 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 8 q15 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 5 q4 17 rfl rfl) (Tropic.Op.subRow q10 q4 q15)
       have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 q18 _ (@Tropic.spot_intro q10 q20 7 q18 17 rfl rfl) q15 _ (@Tropic.spot_intro q10 q20 8 q15 17 rfl rfl) q17 _
         (@Tropic.spot_intro q10 q20 9 q17 17 rfl rfl) (@Tropic.Op.subRow q10 q17 q15))) _ q40
       have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 13 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 14 _ 17 rfl rfl) _ _
         (@Tropic.spot_intro q10 q20 15 _ 17 rfl rfl) (@Tropic.Op.subRow q10 _ _))) _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 16 _ 17 rfl rfl) q5 _ (Tropic.spot_intro q10 q20 11 q5 17 rfl rfl) _ _
         (@Tropic.spot_intro q10 q20 15 _ 17 rfl rfl) (@Tropic.Op.subRow q10 _ q5))
       have q44 := Tropic.spot_intro q10 q20 14 (Tropic.Step.zero q10) 17 rfl rfl
       have q45 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q10))
       have q46 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q43) (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q44 q45)
       have q49 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
       have q51 := fun (q48 : ¬Tropic.Good q10 true false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q10 true true q4) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q4) q49 (Tropic.Step.sign_cover _ _ q48)
       have q52 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q10 q20 5 q4 17 rfl rfl) (Classical.byContradiction q51)
       have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 q18 _ (Tropic.spot_intro q10 q20 7 q18 17 rfl rfl) q15 _ (Tropic.spot_intro q10 q20 8 q15 17 rfl rfl) q17 _
         (Tropic.spot_intro q10 q20 9 q17 17 rfl rfl) (@Tropic.Op.subRow q10 q17 q15))) _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 10 _ 17 rfl rfl) q5 _
         (Tropic.spot_intro q10 q20 11 q5 17 rfl rfl) q4 _ (Tropic.spot_intro q10 q20 5 q4 17 rfl rfl) (@Tropic.Op.subRow q10 q4 q5)))
       have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 q19 _ (Tropic.spot_intro q10 q20 12 q19 17 rfl rfl) q17 _ (Tropic.spot_intro q10 q20 9 q17 17 rfl rfl) q5 _
         (Tropic.spot_intro q10 q20 11 q5 17 rfl rfl) (@Tropic.Op.subRow q10 q5 q17))) _ q40
       have q62 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q61)
       have q63 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q10 q20 10 _ 17 rfl rfl) (Tropic.Op.minX q10 q4 (max 0 x))
       have q64 := Tropic.Lin.plus _ _ _ _ _ q62 (Tropic.Pack.spot (Nat.pow 17 10)) q63
       have q68 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.u) q4 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
       have q128 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q10 q20 13 _ 17 rfl rfl) (Tropic.Op.maxX q10 (Tropic.Step.zero q10) x)
       have q150 := fun (q1 : ¬q6 ≤ q7) => have q78 := (fun (q76 : Tropic.Good q10 false false q18) => have q77 := (@Iff.mpr _ (Tropic.Good q10 true true q18) (Tropic.Op.leSub q10 q17 q15) (Tropic.Step.of_zero _ _ true q76) :); (q1 (Iff.mpr
         (@RTrop.le q3 q6 q7) q77) :) :); have q84 := (fun (q81 : q17 = q15) => have q82 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q17 q15) q81) :); have q83 := (@Iff.mpr _ (Tropic.Good q10 true true q18)
         (Tropic.Op.leSub q10 q17 q15) q82 :); (q1 (Iff.mpr (@RTrop.le q3 q6 q7) q83) :) :); have q85 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q6 q7) (Iff.mpr (@Iff.refl _) q84) :); have q87 := (fun (q80 : ¬Tropic.Cmp q10 q14 q11 q18) =>
         @Iff.mp _ (¬¬Grow q14 1 (q17 - q15)) (@Iff.refl _) q85 (@Iff.mpr _ _ (@Iff.refl _) q80) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 7 q18 17 rfl rfl)
         (Classical.byContradiction q87) q13 (Tropic.Mag.rootMark q10 q14) :); have q96 := (fun (q94 : Tropic.Good q10 true true q18) => q1 (@Iff.mpr _ _ (@RTrop.le q3 q6 q7) (@Iff.mpr _ _ (Tropic.Op.leSub q10 q17 q15) q94)) :);
         have q131 := (fun (q42 : Tropic.Promo q10 true q4 q17) => have q69 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q42) (Tropic.Step.cmp_z _ _ _ _ q68) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q10 q20 9 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl) (@Scale.R.mod q3 q6) q69 (Tropic.Mag.rootMark q10 q14) :); have q71 := (Tropic.Mag.weak _ _ _ q26 _ _
         (Tropic.spot_intro q10 q20 5 q4 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 9 q17 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q42) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q10 q14) :); have q73 := (fun
         (q67 : ¬Tropic.Cmp q10 q14 q4 q11) => have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 5 q4 17 rfl rfl) q67 q13 _ (Tropic.Mag.plus _ _ _ _ q70 _ q71)
         (@Tropic.checked q10 q20 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) (Classical.byContradiction q73) :); have q75 := (@Iff.mp _ (¬Tropic.Cmp q10 q14 q11 q16)
         (@Iff.refl _) q74 :); have q91 := (fun (q66 : Tropic.Promo q10 true q18 q16) => have q79 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q66) q78 :); have q89 := (Tropic.Mag.weak _ _ _ q26 _ _
         (Tropic.spot_intro q10 q20 7 q18 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 6 q16 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q66) q78 (Tropic.Mag.twoMark q10 q14) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q10 q20 6 q16 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl) q75 q79 _ (Tropic.Mag.plus _ _ _ _ q88 _ q89) (@Tropic.checked q10 q20 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :);
         have q92 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q20 6 q16 17 rfl rfl) q91 :); have q98 := (fun (q59 : ¬Tropic.Promo q10 false q18 q19) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q10 q20 12 q19 17 rfl rfl) q59 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 12)) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q92 :); (Tropic.Lin.finish q10 q20 true q18 true
         (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.spot_intro q10 q20 7 q18 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 11)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 17 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.spot
         (Nat.pow 17 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q93) 0 (@Tropic.checked q10 q20 _ 17 rfl rfl) q96 :) :);
         have q99 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q98) :); have q101 := (fun (q58 : ¬Tropic.Cmp q10 q14 q11 q19) => have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q20 12 q19 17 rfl rfl) _ _
         (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl) q58 (Tropic.Step.cmp_link _ q26 _ _ q99 q78) _ (@Tropic.Mag.plus q10 q20 q14 _ q88 _ (@Tropic.Mag.weak q10 q20 q14 q26 q18 _ (Tropic.spot_intro q10 q20 7 q18 17 rfl rfl) q19 _
         (Tropic.spot_intro q10 q20 12 q19 17 rfl rfl) q99 q78 (Tropic.Mag.twoMark q10 q14))) (@Tropic.checked q10 q20 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q100 :) :); have q103 := (fun (q57 : Tropic.Cmp q10 q14 q5 q11) => @Iff.mp _
         (¬Tropic.Cmp q10 q14 q11 q19) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q5) q57) (Classical.byContradiction q101) :); have q108 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q98) :);
         have q109 := (Tropic.Lin.ofGood _ _ true q5 true _ _ (Tropic.spot_intro q10 q20 12 q19 17 rfl rfl) (Tropic.Step.sign_cover _ _ q108) :); have q120 := (fun (q104 : ¬Tropic.Good q10 true true q5) => have q113 := (fun
         (q106 : ¬Tropic.Cmp q10 q26 q5 q17) => have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q20 9 q17 17 rfl rfl) q106 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 17 9))) q107 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q20 _ q5 _ (@Tropic.Lin.radd q10 q20 q19 _
         (Tropic.spot_intro q10 q20 12 q19 17 rfl rfl) q17 _ (Tropic.spot_intro q10 q20 9 q17 17 rfl rfl) q5 _ (Tropic.spot_intro q10 q20 11 q5 17 rfl rfl) (@Tropic.Op.subRow q10 q5 q17))) _ q110 :); (Tropic.Lin.finish q10 q20 true q5 true
         (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.spot_intro q10 q20 11 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 17 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))))) q111 0 (@Tropic.checked q10 q20 _ 17 rfl rfl) q104 :) :);
         have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q20 11 q5 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 9 q17 17 rfl rfl) (Classical.byContradiction q113) (Tropic.Step.cmp_z _ _ _ _ q103)
         (Tropic.Mag.twoMark q10 q14) :); have q116 := (fun (q105 : ¬Tropic.Cmp q10 q14 q5 q11) => have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl) _ _
         (Tropic.spot_intro q10 q20 11 q5 17 rfl rfl) q105 q13 _ (Tropic.Mag.plus _ _ _ _ q70 _ q114) (@Tropic.checked q10 q20 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :) :); have q117 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q5)
         (Classical.byContradiction q116) :); have q118 := (@Iff.mp _ (¬Tropic.Cmp q10 q14 q11 q19) (@Iff.refl _) q117 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q20 12 q19 17 rfl rfl) _ _
         (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl) q118 (Tropic.Step.cmp_link _ q26 _ _ q99 q78) _ (@Tropic.Mag.plus q10 q20 q14 _ q88 _ (@Tropic.Mag.weak q10 q20 q14 q26 q18 _ (Tropic.spot_intro q10 q20 7 q18 17 rfl rfl) q19 _
         (Tropic.spot_intro q10 q20 12 q19 17 rfl rfl) q99 q78 (Tropic.Mag.twoMark q10 q14))) (@Tropic.checked q10 q20 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :); have q122 := (fun (q56 : Tropic.Good q10 true false q5) =>
         have q121 := (Tropic.Step.sign_zero _ _ q56 (Classical.byContradiction q120) :); (Tropic.Step.cmp_z _ _ _ _ q103 q121 :) :); have q124 := (fun (q47 : ¬Tropic.Cmp q10 q26 q5 (Tropic.Op.sub q10 q4 q5)) =>
         have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q10 q20 10 _ 17 rfl rfl) q47 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 5)) q52 (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 17 10))) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q20 _ q5 _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 10 _ 17 rfl rfl) q5 _ (Tropic.spot_intro q10 q20 11 q5 17 rfl rfl) q4 _
         (Tropic.spot_intro q10 q20 5 q4 17 rfl rfl) (@Tropic.Op.subRow q10 q4 q5))) _ q54 :); (Tropic.Lin.finish q10 q20 true q5 false (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.spot_intro q10 q20 11 q5 17 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 17 10))))) q55 0 (@Tropic.checked q10 q20 _ 17 rfl rfl) q122 :) :); have q125 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) (Tropic.Step.cmp_z _ _ _ _ q103) :);
         have q126 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q10 q4 (max 0 x) q125) :); have q127 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q10 q20 16 _ 17 rfl rfl) q126 :); have q129 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.spot (Nat.pow 17 13)) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))) q127 :); (Tropic.Lin.finish q10 q20 true q5 false (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.spot_intro q10 q20 11 q5 17 rfl rfl)
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot (Nat.pow 17 14))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 17 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))))) (Tropic.Pack.spot (Nat.pow 17 14)))
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q129) 0 (@Tropic.checked q10 q20 _ 17 rfl rfl) q122 :) :);
         have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q20 9 q17 17 rfl rfl) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 17 9))) q132 :); have q136 := (fun (q134 : ¬Tropic.Good q10 true false q18) => q1 (@Iff.mpr _ _ (@RTrop.le q3 q6 q7) (@Iff.mpr _ _ (Tropic.Op.leSub q10 q17 q15) (@Tropic.Step.sign_cover q10 q18 q134))) :);
         have q137 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q10 q20 7 q18 17 rfl rfl) (Classical.byContradiction q136) :); have q141 := (fun (q39 : ¬Tropic.Promo q10 true q4 q16) =>
         have q138 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q20 6 q16 17 rfl rfl) q39 :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 7)) q137 (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 17 6))) q138 :); (Tropic.Lin.finish q10 q20 true q4 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q10 q20 5 q4 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
         (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 17 6))))) (Tropic.Lin.plus _ _ _ _ _ q133 _ q139) 0 (@Tropic.checked q10 q20 _ 17 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q4) q49) :) :); have q142 := (Tropic.Step.promo_cmp _ _ _ _
         (Classical.byContradiction q141) :); have q143 := (Tropic.Step.cmp_link _ q26 _ _ q142 (Tropic.Step.cmp_z _ _ _ _ q68) :); have q145 := (fun (q38 : ¬Tropic.Cmp q10 q14 q11 q16) => have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q10 q20 6 q16 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl) q38 q143 _ (@Tropic.Mag.plus q10 q20 q14 _ (@Tropic.Mag.strong q10 q20 q14 _ q11 _ (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl) q4 _
         (Tropic.spot_intro q10 q20 5 q4 17 rfl rfl) q68 q13) _ (@Tropic.Mag.weak q10 q20 q14 q26 q4 _ (Tropic.spot_intro q10 q20 5 q4 17 rfl rfl) q16 _ (Tropic.spot_intro q10 q20 6 q16 17 rfl rfl) q142 (Tropic.Step.cmp_z _ _ _ _ q68)
         (Tropic.Mag.twoMark q10 q14))) (@Tropic.checked q10 q20 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q144 :) :); have q147 := (fun (q37 : Tropic.Cmp q10 q14 q4 q11) => @Iff.mp _ (¬Tropic.Cmp q10 q14 q11 q16) (@Iff.refl _)
         (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) q37) (Classical.byContradiction q145) :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl) _ _
         (Tropic.spot_intro q10 q20 5 q4 17 rfl rfl) q147 q13 _ (@Tropic.Mag.weak q10 q20 _ _ q4 _ (Tropic.spot_intro q10 q20 5 q4 17 rfl rfl) q11 _ (Tropic.spot_intro q10 q20 0 q11 17 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
         (Tropic.Step.cmp_z _ _ _ _ q68) (@Tropic.Mag.leftMark q10 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22))) (@Tropic.checked q10 q20 _ 17 rfl rfl) :); have q149 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q36) q148 :);
         (Tropic.Mag.finish _ _ q149 :)
       exact Classical.byContradiction q150)) z.unit_pos.le
  dim h := by rw [z.axis_strip h]; exact z.axis_dim (z.strip_fits h)
  height x := z.free_axis (z.strip_fits (z.widthClamp x))
  track hx hy ok c := by
    rw [z.axis_strip hx,z.axis_strip hy]
    exact z.axis_track (z.strip_fits hx) (z.strip_fits hy) ok c
  split hx hy p e := by
    rw [z.axis_strip hx,z.axis_strip hy]
    exact z.axis_pair (z.strip_fits hx) (z.strip_fits hy) p e

/-- Supplies the Gallery sections contract. -/
theorem span : z.Span := by
  let := z.hem_bound
  exact ⟨z.star_on,⟨z.scope_sheet,z.seat_covers⟩,Hem.stub _, Hem.page z.sheets⟩
