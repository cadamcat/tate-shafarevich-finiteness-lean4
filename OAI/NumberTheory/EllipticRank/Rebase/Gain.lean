-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Segment
public import OAI.NumberTheory.EllipticRank.Rebase.Mesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

theorem Span.amount_le {z : Plates true} [Rooted z] (b : Span z) :
    b.amount ≤ z.unit := by
  rw [Span.amount]
  refine (sub_le_self _ (z.mass_nonneg _)).trans ?_
  refine le_trans (Sub.dim_mono le_top) ?_
  rw [Sub.dim_top,z.dim_V_mass (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := z.toParams
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q5 := Tropic.Step.one q4
                                    have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                    have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                    let q13 := q2.toSettings
                                    have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                    have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                    have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                                    have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                    have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod
                                      (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                                    exact Classical.byContradiction q19)), Scale.res_one,mul_one]

/-- Cart price drop meets slope floor through Ej12. -/
theorem Watered.gainLaw {z : Plates true} [z.G.Small Quota] (w : Watered z) : GainLaw z := by
  have := w.rooted
  intro b c f hc _
  have m := (Rooted.mesh (z := z)).law
  have hy := (m.width Rooted.roomy hc).2
  have h := b.guard_cart hc.1 hy f
  have g : z.G.res c.floor * _ ≤ _ := b.guard_floor hc.1 hy
  have r : 0 ≤ z.rate := z.Q.δ_nonneg
  unfold Span.gain
  rcases le_total (z.G.res c.floor * b.amount) (z.height (b.guard c.s c.y).zone) with t|t
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := z.toSettings
     let q3 := Scale.R.val (Plates.costCart z c f b.L - Plates.costCart z c f b.U - Scale.res q2.G (Quote.floor c) * Span.amount b)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := 0 - q3
     let q7 := max q6 0
     let q8 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
     let q9 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (Plates.costCart z c f b.L - Plates.costCart z c f b.U) - Scale.R.val (Scale.res q2.G
                                       (Quote.floor c) * Span.amount b)) fun h => Scale.R.val (Scale.res q2.G (Quote.floor c)) * Scale.R.val (Span.amount b)) (Tropic.fork q5 2 (fun h => Scale.R.val (Plates.costCart z c f b.L) - Scale.R.val
                                       (Plates.costCart z c f b.U)) (Tropic.fork q5 3 (fun h => q6) fun h => Tropic.Step.zero q5))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 q7 q6) (Tropic.fork q5 6 (fun h => q7)
       fun h => q8)) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (Scale.R.val (Scale.res q2.G (Quote.floor c)) * Scale.R.val (Span.amount b)) (Scale.R.val (Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone)))
       (Tropic.fork q5 9 (fun h => Scale.R.val (Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone)) fun h => Tropic.Op.sub q5 (Scale.R.val (Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone))
       (Scale.R.val (Plates.costCart z c f b.L) - Scale.R.val (Plates.costCart z c f b.U))))) }
     have q10 := Tropic.spot_intro q5 q9 0 (Scale.R.val (Plates.costCart z c f b.L - Plates.costCart z c f b.U) - Scale.R.val (Scale.res q2.G (Quote.floor c) * Span.amount b)) 23 rfl rfl
     have q11 := Tropic.spot_intro q5 q9 4 (Tropic.Step.zero q5) 23 rfl rfl
     have q12 := Tropic.Op.subRow q5 (Tropic.Step.zero q5) (Scale.R.val (Plates.costCart z c f b.L - Plates.costCart z c f b.U) - Scale.R.val (Scale.res q2.G (Quote.floor c) * Span.amount b))
     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 3 q6 23 rfl rfl) _ _ q10 _ _ q11 q12
     have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q9 5 _ 23 rfl rfl) _ _ (Tropic.spot_intro q5 q9 3 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q9 6 q7 23 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
     have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
     have q16 := Tropic.Lin.radd _ _ _ _ q10 _ _ (@Tropic.spot_intro q5 q9 1 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 2 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _)
     have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (@Tropic.spot_intro q5 q9 7 q8 23 rfl rfl) _ _ q11 q7 _ (Tropic.spot_intro q5 q9 6 q7 23 rfl rfl) (@Tropic.Op.subRow q5 q7 _))) _
       (@Tropic.Lin.rzPlus q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 1 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
       (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 2 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 9 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q15) _ q17
     have q20 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (@Tropic.spot_intro q5 q9 7 q8 23 rfl rfl) _ _ q11 q7 _ (Tropic.spot_intro q5 q9 6 q7 23 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
     let q25 := Tropic.Step.one q5
     have q27 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
     let q28 := q2.bar
     have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q28 q25) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q30 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q28 q25 (And.left q27) (Tropic.Step.cmp_z _ _ _ _ q29)
     have q37 := Tropic.spot_intro q5 q9 8 (Tropic.Op.sub q5 (Scale.R.val (Scale.res q2.G (Quote.floor c)) * Scale.R.val (Span.amount b)) (Scale.R.val (Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone))) 23 rfl rfl
     have q38 := @Iff.mp (Scale.R.val (Scale.res q2.G (Quote.floor c) * Span.amount b) ≤ Scale.R.val (Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone)) (Tropic.Good q5 true true (Tropic.Op.sub q5 (Scale.R.val
       (Scale.res q2.G (Quote.floor c)) * Scale.R.val (Span.amount b)) (Scale.R.val (Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone)))) (@Tropic.Op.leSub q5 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) t)
     have q39 := Tropic.spot_intro q5 q9 10 (Tropic.Op.sub q5 (Scale.R.val (Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone)) (Scale.R.val (Plates.costCart z c f b.L) - Scale.R.val
       (Plates.costCart z c f b.U))) 23 rfl rfl
     have q40 := @Iff.mp (Scale.R.val (Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone) ≤ Scale.R.val (Plates.costCart z c f b.L - Plates.costCart z c f b.U)) (Tropic.Good q5 true true (Tropic.Op.sub q5 (Scale.R.val
       (Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone)) (Scale.R.val (Plates.costCart z c f b.L) - Scale.R.val (Plates.costCart z c f b.U)))) (@Tropic.Op.leSub q5 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) h)
     have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q37 q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q39 q40)
     have q49 := fun (q1 : ¬AlmostLE (Ej 12) 0 q3) => have q26 := (fun (q24 : ¬Tropic.Cmp q5 (Ej 12) q25 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q30 :);
       have q33 := (fun (q19 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => have q21 := (Tropic.Op.maxComp q5 q6 (Tropic.Step.zero q5) q19 :); have q22 := (Tropic.Lin.ofGood _ _ false q7 false _ _
       (Tropic.spot_intro q5 q9 7 q8 23 rfl rfl) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q11 rfl) (Tropic.Pack.spot (Nat.pow 23 7)) q22 :);
       (Tropic.Lin.finish q5 q9 false q7 false (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q5 q9 6 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
       (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0
       (@Tropic.checked q5 q9 _ 23 rfl rfl) q31 :) :); have q34 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q33) :); have q35 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q9 5 _ 23 rfl rfl) q34 :);
       have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q35 :); have q47 := (fun (q42 : Tropic.Good q5 true true q8) => have q43 := (Tropic.Step.sign_zero _ q8
       (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5)) q42 :); have q44 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q9 7 q8 23 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4))
       (Tropic.Lin.ofGood _ _ false q7 false _ _ q11 rfl) (Tropic.Pack.spot (Nat.pow 23 7)) q44 :); (Tropic.Lin.finish q5 q9 false q7 false (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q5 q9 6 q7 23 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
       (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q45) 0 (@Tropic.checked q5 q9 _ 23 rfl rfl) q31 :) :);
       (Tropic.Lin.finish q5 q9 true q8 true (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
          (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q41) 0 (@Tropic.checked q5 q9 _ 23 rfl rfl) q47 :)
     exact Classical.byContradiction q49)
  have u : 0 ≤ z.height (b.guard c.s c.y).zone := z.Q.ht_nonneg _
  rw [add_mul,one_mul] at g
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := Ej 12
   let q3 := z.toSettings
   let q4 := q3.G
   let q5 := Plates.costCart z c f b.L - Plates.costCart z c f b.U
   let q6 := Quote.floor c
   let q7 := Scale.res q4 q6
   let q8 := q7 * Span.amount b
   let q9 := Scale.R.val (q5 - q8)
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Scale.v q4
   let q14 := Tropic.Step.one q12
   have q15 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q16 := q3.bar
   have q17 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.u) q16 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q18 := Tropic.Step.cmp_link q12 (Scale.v q3.r) q16 q14 (And.left q15) (Tropic.Step.cmp_z _ _ _ _ q17)
   let q19 := Tropic.Mag.join q12 q13 q2
   let q20 := Scale.R.val q7
   let q21 := q6 - q20
   let q22 := Scale.R.val (Span.amount b)
   let q23 := q20 * q22
   let q24 := 0 - q9
   let q25 := max q24 0
   let q26 := Scale.R.val (Chassis.rate z.toChassis)
   let q27 := Scale.R.val (Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone)
   let q28 := q26 * q27
   let q29 := Scale.R.val q5 - Scale.R.val q8
   let q30 := Tropic.Op.sub q12 q27 q23
   let q31 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q26
   let q32 := Slack 580000000
   let q33 := Slack 0
   let q34 := Q 510000000
   let q35 := Tropic.Step.zero q12
   let q36 := Tropic.Op.sub q12 q25 q35
   let q37 := q2 - Scale.R.val (Scale.res q4 q2)
   let q38 : (Tropic.Basis q12) := { base := 31, env := Tropic.fork q12 17 (Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q21) fun h => q14) (Tropic.fork q12 2 (fun h => Tropic.Step.cost q12 q2)
                                       fun h => q2)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => q20) fun h => q22) (Tropic.fork q12 6 (fun h => q23) (Tropic.fork q12 7 (fun h => q25) fun h => q26)))) (Tropic.fork q12 12
                                       (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q27) fun h => q28) (Tropic.fork q12 11 (fun h => q29) fun h => q30)) (Tropic.fork q12 14 (Tropic.fork q12 13 (fun h => q31) fun h =>
                                       Tropic.Op.sub q12 q6 q32) (Tropic.fork q12 15 (fun h => q32) (Tropic.fork q12 16 (fun h => q6) fun h => q33))))) (Tropic.fork q12 26 (Tropic.fork q12 21 (Tropic.fork q12 19 (Tropic.fork q12 18
     (fun h => Tropic.Step.cost q12 q32) fun h => Tropic.Op.sub q12 (Ej 0) q2) (Tropic.fork q12 20 (fun h => Ej 0) fun h => Tropic.Op.sub q12 (Ej 0) q34)) (Tropic.fork q12 23 (Tropic.fork q12 22 (fun h => q34) fun h =>
     Tropic.Op.sub q12 q33 q34) (Tropic.fork q12 24 (fun h => q27 + Scale.R.val (Chassis.rate z.toChassis * Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone)) (Tropic.fork q12 25 (fun h => Tropic.Op.sub q12 q23
     (q27 + Scale.R.val (Chassis.rate z.toChassis * Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone))) fun h => Scale.R.val (Plates.costCart z c f b.L) - Scale.R.val (Plates.costCart z c f b.U))))) (Tropic.fork q12 31
     (Tropic.fork q12 28 (Tropic.fork q12 27 (fun h => q24) fun h => q35) (Tropic.fork q12 29 (fun h => Tropic.Op.sub q12 q25 q24) (Tropic.fork q12 30 (fun h => q36) fun h => Tropic.Op.sub q12 q27 (Scale.R.val
     (Plates.costCart z c f b.L) - Scale.R.val (Plates.costCart z c f b.U))))) (Tropic.fork q12 33 (Tropic.fork q12 32 (fun h => Tropic.Op.sub q12 (Scale.R.val (Chassis.unit z.toChassis)) (Scale.R.val (Scale.res q4 q2))) fun h =>
     Scale.R.val (Scale.res q4 q2)) (Tropic.fork q12 34 (fun h => Scale.R.val (Chassis.unit z.toChassis)) (Tropic.fork q12 35 (fun h => Tropic.Op.sub q12 q22 (Scale.R.val (Chassis.unit z.toChassis))) fun h => q37))))) }
   have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q38 1 q14 31 rfl rfl)
   have q40 := Tropic.spot_intro q12 q38 2 (Tropic.Step.cost q12 q2) 31 rfl rfl
   have q41 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q19)
   have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q39) _ (Tropic.Mag.marked _ _ _ _ _ q40 q41)
   have q43 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 12 rfl)
   have q44 := @Iff.mp _ (¬Tropic.Cmp q12 (Ej 0) q2 q14) (@Iff.refl _) q43
   let q45 := Tropic.Step.two q12
   have q46 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q12 q2) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q12 q19)
   have q48 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q38 18 _ 31 rfl rfl) (Tropic.Mag.rootMark q12 q32)
   have q49 := Tropic.Mag.ofUnit _ _ q32 _ q39
   have q52 := fun (q50 : Tropic.Good q12 false false q32) => @Iff.mp (0 < q32) (¬Tropic.Good q12 true true q32) (Tropic.Op.ltNot q12 q35 q32) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q12 q32 true q50)
   have q53 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q12 q38 15 q32 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 18 _ 31 rfl rfl) (Tropic.Step.cost_lb q12 q32) q52 (Tropic.Mag.twoMark q12 q32)
   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 21 _ 31 rfl rfl) q34 _ (@Tropic.spot_intro q12 q38 22 q34 31 rfl rfl) _ _
     (@Tropic.spot_intro q12 q38 20 _ 31 rfl rfl) (@Tropic.Op.subRow q12 _ q34))) _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 23 _ 31 rfl rfl) q34 _ (@Tropic.spot_intro q12 q38 22 q34 31 rfl rfl) q33 _
     (Tropic.spot_intro q12 q38 17 q33 31 rfl rfl) (@Tropic.Op.subRow q12 q33 q34))
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 19 _ 31 rfl rfl) q2 _ (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 20 _ 31 rfl rfl)
     (@Tropic.Op.subRow q12 _ q2)) _ q55
   have q59 := Tropic.spot_intro q12 q38 19 (Tropic.Op.sub q12 (Ej 0) q2) 31 rfl rfl
   have q60 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (Ej 0) q2)) (Tropic.Op.leSub q12 (Ej 0) q2) (@And.left _ _ (@Ej_trigger _))
   have q61 := @Iff.mp _ (Tropic.Good q12 false false (Tropic.Op.sub q12 (Ej 0) q34)) (Tropic.Op.eqSub q12 (Ej 0) q34) (And.left (And.right (Ej_trigger 17)))
   have q62 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (@Tropic.spot_intro q12 q38 21 _ 31 rfl rfl) (Tropic.Step.of_zero _ _ false q61)
   have q63 := And.right (And.right (And.right (Slack_growth 0)))
   have q64 := @Iff.mp _ (Tropic.Good q12 false false (Tropic.Op.sub q12 q33 q34)) (Tropic.Op.eqSub q12 q33 q34) q63
   have q65 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (@Tropic.spot_intro q12 q38 23 _ 31 rfl rfl) (Tropic.Step.of_zero _ _ true q64)
   have q66 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 21)) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))) q65
   have q67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q59 q60) _ q66
   have q69 := fun (q54 : ¬Tropic.Promo q12 true q33 q2) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) q54 :); have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q56)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q57 :); (Tropic.Lin.finish q12 q38 true q33 true (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.spot_intro q12 q38 17 q33 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 31 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.spot (Nat.pow 31 22)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 23)) (Tropic.Pack.spot (Nat.pow 31 22)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 31 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23)))))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q67) 0
                                                                     (@Tropic.checked q12 q38 _ 31 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q12 q35 q33) (@And.left _ _ (Slack_growth 0))) :)
   have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
   have q71 := @Nat.le_of_ble_eq_true (Nat.succ 0) 580000000 rfl
   have q72 := @Iff.mp _ (¬Tropic.Cmp q12 q32 q33 q14) (@Iff.refl _) (Slack_gap q71)
   have q73 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q12 q38 17 q33 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) q70 (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Mag.twoMark q12 q32)
   have q77 := Tropic.checked q12 q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))))))) 31 rfl rfl
   have q79 := fun (q47 : Tropic.Cmp q12 q45 q2 q32) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 15 q32 31 rfl rfl) q47 (Tropic.Step.cmp_z _ _ _ _ q44)
     (Tropic.Mag.twoMark q12 q32) :); have q75 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) :); have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q48) _ q75 :);
     have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 1 q14 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 17 q33 31 rfl rfl) q72 q18 _ q76 q77 :); (Tropic.Mag.finish _ _ q78 :)
   have q80 := Tropic.Mag.strong _ _ q19 _ _ _ (Tropic.spot_intro q12 q38 15 q32 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) q79 q52
   have q83 := Tropic.spot_intro q12 q38 14 (Tropic.Op.sub q12 q6 q32) 31 rfl rfl
   have q84 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q6 q32)) (Tropic.Op.leSub q12 q6 q32) (And.right (MeshLaw.floor m hc))
   have q97 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q38 12 q30 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 6 q23 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl) (Tropic.Op.subRow q12 q27 q23)
   have q98 := Tropic.Lin.rzPlus _ _ _ q97 _ (@Tropic.Lin.rzPlus q12 q38 _ (@Tropic.Lin.radd q12 q38 q27 _ (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl) q28 _ (@Tropic.spot_intro q12 q38 10 q28 31 rfl rfl) _ _
     (@Tropic.spot_intro q12 q38 24 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 25 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 24 _ 31 rfl rfl) q23 _ (Tropic.spot_intro q12 q38 6 q23 31 rfl rfl)
     (@Tropic.Op.subRow q12 q23 _)))
   have q100 := Tropic.spot_intro q12 q38 25 (Tropic.Op.sub q12 q23 (q27 + Scale.R.val (Chassis.rate z.toChassis * Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone))) 31 rfl rfl
   have q101 := @Iff.mp (Scale.R.val q8 ≤ Scale.R.val (Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone + Chassis.rate z.toChassis * Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone))
     (Tropic.Good q12 true true (Tropic.Op.sub q12 q23 (q27 + Scale.R.val (Chassis.rate z.toChassis * Chassis.height z.toChassis (Span.guard b (Quote.s c) (Quote.y c)).zone)))) (@Tropic.Op.leSub q12 q23 _) (@Iff.mp _ _
     (@RTrop.le q4 q8 _) g)
   have q106 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 q24 _ (@Tropic.spot_intro q12 q38 27 q24 31 rfl rfl) q29 _ (@Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) q35 _
     (@Tropic.spot_intro q12 q38 28 q35 31 rfl rfl) (@Tropic.Op.subRow q12 q35 q29))) _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 29 _ 31 rfl rfl) q24 _ (@Tropic.spot_intro q12 q38 27 q24 31 rfl rfl) q25 _
     (@Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) (@Tropic.Op.subRow q12 q25 q24))
   have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q38 q29 _ (@Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) q23 _ (Tropic.spot_intro q12 q38 6 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 26 _ 31 rfl rfl)
     (@Tropic.Op.subRow q12 _ q23)) _ q106
   have q108 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 q36 _ (Tropic.spot_intro q12 q38 30 q36 31 rfl rfl) q35 _ (@Tropic.spot_intro q12 q38 28 q35 31 rfl rfl) q25 _
     (@Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) (@Tropic.Op.subRow q12 q25 q35))) _ (@Tropic.Lin.rzPlus q12 q38 _ (@Tropic.Lin.rzNeg q12 q38 _ q97) _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 31 _ 31 rfl rfl) _ _
     (@Tropic.spot_intro q12 q38 26 _ 31 rfl rfl) q27 _ (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl) (@Tropic.Op.subRow q12 q27 _)))
   have q109 := Tropic.Lin.ofZero _ _ true q36 _ (Tropic.Lin.rzPlus _ _ _ q107 _ q108)
   have q111 := Tropic.Lin.ofZero _ _ false q25 _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 q36 _ (Tropic.spot_intro q12 q38 30 q36 31 rfl rfl) q35 _ (@Tropic.spot_intro q12 q38 28 q35 31 rfl rfl) q25 _
     (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) (@Tropic.Op.subRow q12 q25 q35)))
   have q112 := Tropic.Lin.ofGood _ _ false q25 false _ _ (Tropic.spot_intro q12 q38 28 q35 31 rfl rfl) rfl
   have q124 := Tropic.spot_intro q12 q38 31 (Tropic.Op.sub q12 q27 (Scale.R.val (Plates.costCart z c f b.L) - Scale.R.val (Plates.costCart z c f b.U))) 31 rfl rfl
   have q125 := @Iff.mp (q27 ≤ Scale.R.val q5) (Tropic.Good q12 true true (Tropic.Op.sub q12 q27 (Scale.R.val (Plates.costCart z c f b.L) - Scale.R.val (Plates.costCart z c f b.U)))) (@Tropic.Op.leSub q12 q27 _) (@Iff.mp _ _
     (@RTrop.le q4 _ q5) h)
   have q154 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q19)
   have q157 := Tropic.Lin.ofZero _ _ false q31 _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 q31 _ (Tropic.spot_intro q12 q38 13 q31 31 rfl rfl) q26 _ (Tropic.spot_intro q12 q38 8 q26 31 rfl rfl) q35 _
     (Tropic.spot_intro q12 q38 28 q35 31 rfl rfl) (@Tropic.Op.subRow q12 q35 q26)))
   have q158 := Tropic.Lin.ofGood _ _ false q31 true _ _ (Tropic.spot_intro q12 q38 28 q35 31 rfl rfl) rfl
   have q171 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q38 _ _ q83 q32 _ (Tropic.spot_intro q12 q38 15 q32 31 rfl rfl) q6 _ (Tropic.spot_intro q12 q38 16 q6 31 rfl rfl) (@Tropic.Op.subRow q12 q6 q32)) _ (@Tropic.Lin.rzNeg q12 q38 _
     (@Tropic.Lin.radd q12 q38 q21 _ (@Tropic.spot_intro q12 q38 0 q21 31 rfl rfl) q20 _ (Tropic.spot_intro q12 q38 4 q20 31 rfl rfl) q6 _ (Tropic.spot_intro q12 q38 16 q6 31 rfl rfl) (@Tropic.Op.subRow q12 q6 q20)))
   have q173 := Tropic.Mag.marked _ _ _ _ _ q40 (Tropic.Mag.rootMark q12 q2)
   have q175 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q38 q29 _ (@Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) q23 _ (Tropic.spot_intro q12 q38 6 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 26 _ 31 rfl rfl)
     (@Tropic.Op.subRow q12 _ q23)) _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 q24 _ (@Tropic.spot_intro q12 q38 27 q24 31 rfl rfl) q29 _ (@Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) q35 _
     (Tropic.spot_intro q12 q38 28 q35 31 rfl rfl) (@Tropic.Op.subRow q12 q35 q29)))
   have q176 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 q36 _ (Tropic.spot_intro q12 q38 30 q36 31 rfl rfl) q35 _ (Tropic.spot_intro q12 q38 28 q35 31 rfl rfl) q25 _
     (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) (@Tropic.Op.subRow q12 q25 q35))) _ (@Tropic.Lin.radd q12 q38 _ _ q124 _ _ (@Tropic.spot_intro q12 q38 26 _ 31 rfl rfl) q27 _ (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl)
     (@Tropic.Op.subRow q12 q27 _))
   have q177 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 29 _ 31 rfl rfl) q24 _ (@Tropic.spot_intro q12 q38 27 q24 31 rfl rfl) q25 _ (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl)
     (@Tropic.Op.subRow q12 q25 q24)) _ q176
   have q178 := Tropic.Lin.ofZero _ _ true q36 _ (Tropic.Lin.rzPlus _ _ _ q175 _ q177)
   have q181 := @Iff.mp _ (Tropic.Good q12 true false q27) (@RTrop.le q4 _ _) u
   have q182 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl) q181
   have q183 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 9)) q182 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 31))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q124 q125)
   have q189 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q12 q2) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q12 q2)
   have q190 := Tropic.Mag.times _ _ _ _ q189 2
   have q194 := Tropic.Mag.strong _ _ q2 _ _ _ (Tropic.spot_intro q12 q38 15 q32 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) q79 q52
   have q198 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q38 q29 _ (Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) q23 _ (Tropic.spot_intro q12 q38 6 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 26 _ 31 rfl rfl)
     (@Tropic.Op.subRow q12 _ q23)) _ (@Tropic.Lin.rzPlus q12 q38 _ (@Tropic.Lin.rzNeg q12 q38 _ q97) _ (@Tropic.Lin.radd q12 q38 _ _ q124 _ _ (@Tropic.spot_intro q12 q38 26 _ 31 rfl rfl) q27 _ (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl)
     (@Tropic.Op.subRow q12 q27 _)))
   have q204 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q38 27 q24 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 28 q35 31 rfl rfl) (Tropic.Op.subRow q12 q35 q29)
   have q205 := Tropic.Lin.rzPlus _ _ _ q204 _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 29 _ 31 rfl rfl) q24 _ (Tropic.spot_intro q12 q38 27 q24 31 rfl rfl) q25 _
     (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) (@Tropic.Op.subRow q12 q25 q24)))
   have q206 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q25 _ q205) (Tropic.Pack.spot (Nat.pow 31 28)) q112
   have q212 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 29 _ 31 rfl rfl) q24 _ (Tropic.spot_intro q12 q38 27 q24 31 rfl rfl) q25 _ (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl)
     (@Tropic.Op.subRow q12 q25 q24)) _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 q36 _ (Tropic.spot_intro q12 q38 30 q36 31 rfl rfl) q35 _ (Tropic.spot_intro q12 q38 28 q35 31 rfl rfl) q25 _
     (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) (@Tropic.Op.subRow q12 q25 q35)))
   have q213 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q38 _ q204) _ q212
   have q214 := Tropic.Lin.ofGood _ _ true q29 false _ _ (Tropic.spot_intro q12 q38 30 q36 31 rfl rfl) (Tropic.Op.maxY q12 q24 q35)
   have q228 := @Iff.mp (q27 ≤ Scale.R.val q8) (Tropic.Good q12 true true q30) (Tropic.Op.leSub q12 q27 q23) (@Iff.mp _ _ (@RTrop.le q4 _ q8) t)
   have q229 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q12 q38 12 q30 31 rfl rfl) q228
   have q246 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 35 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 34 _ 31 rfl rfl) q22 _ (Tropic.spot_intro q12 q38 5 q22 31 rfl rfl)
     (@Tropic.Op.subRow q12 q22 _)) _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 q37 _ (@Tropic.spot_intro q12 q38 36 q37 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 33 _ 31 rfl rfl) q2 _
     (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) (@Tropic.Op.subRow q12 q2 _)))
   have q247 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 32 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 33 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 34 _ 31 rfl rfl)
     (@Tropic.Op.subRow q12 _ _)) _ q246
   have q250 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 _ _) (@Iff.mp _ _ (@RTrop.eq q4 _ _) (@unit z qi1 w)))
   have q251 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q12 q38 32 _ 31 rfl rfl) q250
   have q252 := Tropic.spot_intro q12 q38 35 (Tropic.Op.sub q12 q22 (Scale.R.val (Chassis.unit z.toChassis))) 31 rfl rfl
   have q253 := Tropic.Op.leSub q12 q22 (Scale.R.val (Chassis.unit z.toChassis))
   have q254 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q22 (Scale.R.val (Chassis.unit z.toChassis)))) q253 (@Iff.mp _ _ (@RTrop.le q4 _ _) (@Span.amount_le z this b))
   have q265 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q39)
   have q284 := @Iff.mp _ (Tropic.Good q12 true false q22) (@RTrop.le q4 0 (Span.amount b)) (@Span.amount_nonneg z b)
   have q310 := Tropic.checked q12 q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))))))) 31 rfl rfl
   have q313 := fun (q1 : ¬AlmostLE q2 0 q9) => have q116 := (fun (q115 : ¬Tropic.Cmp q12 q2 q14 q25) => q1 (@Iff.mpr _ _ (@Iff.refl _) q115) :); have q117 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q116) q18 :);
     have q119 := (fun (q110 : ¬Tropic.Good q12 false false (Tropic.Op.sub q12 q25 q24)) => have q113 := (Tropic.Lin.ofGood _ _ false q25 false _ _ (Tropic.spot_intro q12 q38 30 q36 31 rfl rfl) (Tropic.Op.maxComp q12 q24 q35 q110) :);
     have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 28)) q112 (Tropic.Pack.spot (Nat.pow 31 30)) q113 :); (Tropic.Lin.finish q12 q38 false q25 false (Tropic.Pack.spot (Nat.pow 31 7))
     (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.Pack.spot (Nat.pow 31 30)))) (Tropic.Lin.plus _ _ _ _ _ q111 _ q114) 0 (@Tropic.checked q12 q38 _ 31 rfl rfl) q117 :) :);
     have q120 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q119) :); have q121 := (Tropic.Lin.ofGood _ _ _ q36 _ _ _ (@Tropic.spot_intro q12 q38 29 _ 31 rfl rfl) q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ q109
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))) q121 :); have q132 := (fun (q127 : Tropic.Good q12 true true q36) => have q128 := (Tropic.Step.sign_zero _ q36 (Tropic.Op.maxY q12 q24 q35) q127 :);
     have q129 := (Tropic.Lin.ofGood _ _ false q25 false _ _ (Tropic.spot_intro q12 q38 30 q36 31 rfl rfl) q128 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 28)) q112 (Tropic.Pack.spot (Nat.pow 31 30)) q129 :);
     (Tropic.Lin.finish q12 q38 false q25 false (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 30))
     (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.Pack.spot (Nat.pow 31 30)))) (Tropic.Lin.plus _ _ _ _ _ q111 _ q130) 0
     (@Tropic.checked q12 q38 _ 31 rfl rfl) q117 :) :); have q134 := (fun (q105 : ¬Tropic.Cmp q12 q45 q36 q30) => have q123 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q38 12 q30 31 rfl rfl) q105 :);
     have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) q123 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 31))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q124 q125) :); (Tropic.Lin.finish q12 q38 true q36 true
     (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.spot_intro q12 q38 30 q36 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11))
     (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.Pack.spot (Nat.pow 31 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 29)) (Tropic.Pack.spot (Nat.pow 31 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31))
     (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 31))))) (Tropic.Lin.plus _ _ _ _ _ q122 _ q126) 0 (@Tropic.checked q12 q38 _ 31 rfl rfl) q132 :) :); have q137 := (fun (q135 : Tropic.Good q12 false false q36) => Tropic.Lin.finish q12 q38 false q25 false
     (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 28)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.Pack.spot (Nat.pow 31 30)))) (@Tropic.Lin.plus q12 q38 _ q25 _ q111 _ (@Tropic.Lin.plus q12 q38 _ q25 _ q112 _
     (@Tropic.Lin.ofGood q12 q38 _ q25 _ q36 _ (Tropic.spot_intro q12 q38 30 q36 31 rfl rfl) q135))) 0 (@Tropic.checked q12 q38 _ 31 rfl rfl) q117 :); have q140 := (fun (q104 : Tropic.Good q12 true false q30) =>
     have q138 := (Tropic.Step.sign_zero _ _ q104 (@Iff.mp _ _ (@Tropic.Op.leSub q12 q27 q23) (@Iff.mp _ _ (@RTrop.le q4 _ q8) t)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q134) q137 q138 :) :); have q142 := (fun
     (q96 : ¬Tropic.Cmp q12 q45 q30 q28) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q38 10 q28 31 rfl rfl) q96 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 10))) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q100 q101) :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q30 _ q98) _ q102 :);
     (Tropic.Lin.finish q12 q38 true q30 false (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q12 q38 12 q30 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12))
     (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))))) q103 0 (@Tropic.checked q12 q38 _ 31 rfl rfl) q140 :) :); have q143 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q134) q137 :);
     have q145 := (fun (q95 : Tropic.Good q12 false false q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q142) q143 (Tropic.Step.prod_left q12 q26 q27 q28 rfl q95) :); have q150 := (fun (q147 : @Eq (NSA.Obj.El (fixed ℝ))
     (@Scale.R.val q4 0) q26) => have q148 := (Tropic.Step.prod_left q12 q26 q27 q28 rfl (@Iff.mp _ _ (@Tropic.Op.eqZero q12 q26) q147) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q142) q143 q148 :) :);
     have q151 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 0 (Chassis.rate z.toChassis)) (Iff.mpr (@Iff.refl _) q150) :); have q153 := (fun (q146 : ¬Tropic.Cmp q12 q13 q14 q31) => @Iff.mp _ (¬¬Grow q13 1 q31) (@Iff.refl _) q151 (@Iff.mpr _ _
     (@Iff.refl _) q146) :); have q155 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 1 q14 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 13 q31 31 rfl rfl) (Classical.byContradiction q153) q18 q154 :);
     have q161 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q153) q18 :); have q163 := (fun (q156 : ¬Tropic.Cmp q12 q45 q31 q26) => have q159 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q12 q38 8 q26 31 rfl rfl) q156 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))) q158 (Tropic.Pack.spot (Nat.pow 31 8)) q159 :); (Tropic.Lin.finish q12 q38 false q31 true
     (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q12 q38 13 q31 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Lin.plus _ _ _ _ _ q157 _ q160) 0
     (@Tropic.checked q12 q38 _ 31 rfl rfl) q161 :) :); have q164 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 13 q31 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 8 q26 31 rfl rfl) (Classical.byContradiction q163) q161
     (Tropic.Mag.twoMark q12 q19) :); have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 8 q26 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 1 q14 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@rebate z qi1 w)) q145 _
     (Tropic.Mag.plus _ _ _ _ q155 _ q164) (@Tropic.checked q12 q38 _ 31 rfl rfl) :); have q167 := (fun (q10 : ¬Tropic.Cmp q12 q13 q6 q14) => have q89 := (fun (q87 : Tropic.Good q12 true true q6) => have q88 := (Tropic.Step.sign_zero q12 q6
     (And.left (MeshLaw.floor m hc)) q87 :); (Tropic.Step.cmp_z _ _ _ _ q10 q88 :) :); have q91 := (fun (q81 : ¬Tropic.Cmp q12 q45 q6 q32) => have q82 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q38 15 q32 31 rfl rfl) q81 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))
     (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q83 q84) :); have q86 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q38 _ q6 _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 14 _ 31 rfl rfl) q32 _
     (Tropic.spot_intro q12 q38 15 q32 31 rfl rfl) q6 _ (Tropic.spot_intro q12 q38 16 q6 31 rfl rfl) (@Tropic.Op.subRow q12 q6 q32))) _ q85 :); (Tropic.Lin.finish q12 q38 true q6 true (Tropic.Pack.spot (Nat.pow 31 16))
     (Tropic.spot_intro q12 q38 16 q6 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) q86 0 (@Tropic.checked q12 q38 _ 31 rfl rfl) q89 :) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q38 16 q6 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 15 q32 31 rfl rfl) (Classical.byContradiction q91) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q12 q19) :); have q93 := (Tropic.Mag.plus _ _ _ _ q46 _
     (Tropic.Mag.plus _ _ _ _ q80 _ q92) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 1 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 16 q6 31 rfl rfl) q10 q18 _ (Tropic.Mag.plus _ _ _ _ q42 _ q93)
     (@Tropic.checked q12 q38 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q94 q165) :) :); have q168 := (Tropic.Op.impApp _ _ (@Scale.res_approx q4 q6) (Classical.byContradiction q167) :); have q169 := (@Iff.mp _
     (¬Tropic.Cmp q12 q13 q14 q21) (@Iff.refl _) q168 :); have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))) q121 _ q183 :); have q186 := (fun (q174 : ¬Tropic.Promo q12 true q36 q23) =>
     have q179 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q38 6 q23 31 rfl rfl) q174 :); have q180 := (Tropic.Lin.plus _ _ _ _ _ q178 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q179 :);
     (Tropic.Lin.finish q12 q38 true q36 true (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.spot_intro q12 q38 30 q36 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.Pack.spot
     (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 29)) (Tropic.Pack.spot (Nat.pow 31 27))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31)) (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 31)))))) (Tropic.Lin.plus _ _ _ _ _ q180 _ q184) 0
     (@Tropic.checked q12 q38 _ 31 rfl rfl) q132 :) :); have q187 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q186) :); have q188 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q38 4 q20 31 rfl rfl) _ _
     (Tropic.spot_intro q12 q38 5 q22 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 6 q23 31 rfl rfl) rfl (Tropic.Step.cmp_link _ q45 _ _ q187 q137) :); have q191 := (Tropic.Mag.ofUnit _ _ q2 _ q188 :); have q192 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q173 2) _ (Tropic.Mag.plus _ _ _ _ q190 _ q191) :); have q193 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 1 q14 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl)
     (Classical.byContradiction q116) q18 (Tropic.Mag.rootMark q12 q2) :); have q195 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q38 q2 _ (@Tropic.Mag.ofMul q12 q38 q26 _ (Tropic.spot_intro q12 q38 8 q26 31 rfl rfl) q27 _
     (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl) q28 _ (Tropic.spot_intro q12 q38 10 q28 31 rfl rfl) rfl (@Tropic.Step.cmp_link q12 q45 q30 q28 (Classical.byContradiction q142) q143))) _ q194 :);
     have q196 := (Tropic.Mag.plus _ _ _ _ q192 _ (Tropic.Mag.plus _ _ _ _ q193 _ q195) :); have q210 := (fun (q203 : ¬Tropic.Cmp q12 q45 q25 q29) => have q207 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) q203 :); have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q207 (Tropic.Pack.spot (Nat.pow 31 29)) (@Tropic.Lin.ofGood q12 q38 _ q25 _ _ _
     (@Tropic.spot_intro q12 q38 29 _ 31 rfl rfl) (Classical.byContradiction q119)) :); (Tropic.Lin.finish q12 q38 false q25 false (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 29)) (Tropic.Pack.spot (Nat.pow 31 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))) (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 11))) (Tropic.Pack.spot (Nat.pow 31 29)))) (Tropic.Lin.plus _ _ _ _ _ q206 _ q208) 0 (@Tropic.checked q12 q38 _ 31 rfl rfl) q117 :) :); have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 29))) (@Tropic.Lin.ofGood q12 q38 _ q29 _ _ _ (@Tropic.spot_intro q12 q38 29 _ 31 rfl rfl) q120) (Tropic.Pack.spot (Nat.pow 31 30)) q214 :); have q216 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q29 _ q213) _ q215 :); have q218 := (fun (q211 : ¬Tropic.Good q12 true true q29) => Tropic.Lin.finish q12 q38 true q29 true (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.spot_intro q12 q38 11 q29 31 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 29)) (Tropic.Pack.spot (Nat.pow 31 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Pack.spot (Nat.pow 31 30)))) q216 0
     (@Tropic.checked q12 q38 _ 31 rfl rfl) q211 :); have q221 := (fun (q202 : Tropic.Good q12 true false q29) => have q219 := (Tropic.Step.sign_zero _ _ q202 (Classical.byContradiction q218) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q210) q117 q219 :) :); have q223 := (fun (q197 : ¬Tropic.Cmp q12 q45 q29 q30) => have q199 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q38 12 q30 31 rfl rfl) q197 :);
     have q200 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) q199 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 31))) (@Tropic.Lin.ofGood q12 q38 _ q29 _ _ _ q124 q125) :); have q201 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q29 _ q198) _ q200 :); (Tropic.Lin.finish q12 q38 true q29 false (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31)) (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 9)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 31))))) q201 0 (@Tropic.checked q12 q38 _ 31 rfl rfl) q221 :) :);
     have q224 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q210) q117 :); have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 12 q30 31 rfl rfl)
     (Classical.byContradiction q223) q224 (Tropic.Mag.twoMark q12 q2) :); have q235 := (fun (q232 : Tropic.Good q12 true true q27) => have q233 := (Tropic.Step.prod_right q12 q26 q27 q28 rfl (Tropic.Step.sign_zero _ _ q181 q232) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q142) q143 q233 :) :); have q237 := (fun (q226 : ¬Tropic.Cmp q12 q45 q27 q23) => have q227 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q38 6 q23 31 rfl rfl) q226 :); have q230 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q227 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q229 :);
     have q231 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q38 _ q27 _ q97) _ q230 :); (Tropic.Lin.finish q12 q38 true q27 true (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) q231 0 (@Tropic.checked q12 q38 _ 31 rfl rfl) q235 :) :); have q240 := (fun (q238 : Tropic.Good q12 false false q27) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q142) q143 (Tropic.Step.prod_right q12 q26 q27 q28 rfl q238) :); have q241 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 6 q23 31 rfl rfl)
     (Classical.byContradiction q237) q240 (Tropic.Mag.twoMark q12 q2) :); have q242 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 11 q29 31 rfl rfl)
     (Classical.byContradiction q210) q117 (Tropic.Mag.twoMark q12 q2) :); have q243 := (Tropic.Mag.plus _ _ _ _ q225 _ (Tropic.Mag.plus _ _ _ _ q241 _ q242) :); have q244 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q38 12 q30 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 10 q28 31 rfl rfl) (Classical.byContradiction q142) q143 (Tropic.Mag.twoMark q12 q2) :); have q258 := (fun (q256 : ¬Tropic.Cmp q12 q13 q2 q14) =>
     have q257 := (Tropic.Mag.joinOut _ _ _ _ (@Tropic.Mag.forceOut q12 q38 q19 q13 q14 _ (Tropic.spot_intro q12 q38 1 q14 31 rfl rfl) q2 _ (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) q256 q18 _ (@Tropic.Mag.plus q12 q38 q19 _
     (Tropic.Mag.ofUnit _ _ q19 _ q39) _ (@Tropic.Mag.plus q12 q38 q19 _ (Tropic.Mag.marked _ _ _ _ _ q40 q41) _ q46)) (@Tropic.checked q12 q38 _ 31 rfl rfl)) q165 :); (Tropic.Mag.finish _ _ q257 :) :); have q259 := (Tropic.Op.impApp _ _
     (@Scale.res_approx q4 q2) (Classical.byContradiction q258) :); have q260 := (@Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q37) (@Iff.refl _) q259 :); have q263 := (fun (q261 : Tropic.Good q12 false false q22) =>
     Tropic.Step.cmp_link _ q45 _ _ q187 q137 (Tropic.Step.prod_right q12 q20 q22 q23 rfl q261) :); have q266 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q265 2) _ (@Tropic.Mag.ofUnit q12 q38 q19 _ q188) :);
     have q267 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 1 q14 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) (Classical.byContradiction q116) q18 q41 :); have q268 := (Tropic.Mag.strong _ _ q19 _ _ _
     (Tropic.spot_intro q12 q38 8 q26 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 1 q14 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@rebate z qi1 w)) q145 :); have q269 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q38 q19 _
     (@Tropic.Mag.ofMul q12 q38 q26 _ (Tropic.spot_intro q12 q38 8 q26 31 rfl rfl) q27 _ (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl) q28 _ (Tropic.spot_intro q12 q38 10 q28 31 rfl rfl) rfl (@Tropic.Step.cmp_link q12 q45 q30 q28
     (Classical.byContradiction q142) q143))) _ q268 :); have q270 := (Tropic.Mag.plus _ _ _ _ q266 _ (Tropic.Mag.plus _ _ _ _ q267 _ q269) :); have q273 := (fun (q271 : Tropic.Good q12 false false q20) =>
     Tropic.Step.cmp_link _ q45 _ _ q187 q137 (Tropic.Step.prod_left q12 q20 q22 q23 rfl q271) :); have q274 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 4 q20 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 1 q14 31 rfl rfl)
     (@Scale.R.mod q4 q7) q273 q154 :); have q275 := (Tropic.Mag.plus _ _ _ _ q274 _ (@Tropic.Mag.plus q12 q38 q19 _ (@Tropic.Mag.weak q12 q38 q19 q45 q29 _ (Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) q30 _
     (Tropic.spot_intro q12 q38 12 q30 31 rfl rfl) (Classical.byContradiction q223) q224 (Tropic.Mag.twoMark q12 q19)) _ (@Tropic.Mag.weak q12 q38 q19 q45 q27 _ (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl) q23 _
     (Tropic.spot_intro q12 q38 6 q23 31 rfl rfl) (Classical.byContradiction q237) q240 (Tropic.Mag.twoMark q12 q19))) :); have q279 := (fun (q255 : Tropic.Promo q12 false q22 q37) => have q264 := (Tropic.Step.cmp_link _ q45 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q255) q263 :); have q276 := (Tropic.Mag.plus _ _ _ _ q275 _ (@Tropic.Mag.plus q12 q38 q19 _ (@Tropic.Mag.weak q12 q38 q19 q45 q25 _ (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) q29 _
     (Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) (Classical.byContradiction q210) q117 (Tropic.Mag.twoMark q12 q19)) _ (@Tropic.Mag.plus q12 q38 q19 _ (@Tropic.Mag.weak q12 q38 q19 q45 q30 _
     (Tropic.spot_intro q12 q38 12 q30 31 rfl rfl) q28 _ (Tropic.spot_intro q12 q38 10 q28 31 rfl rfl) (Classical.byContradiction q142) q143 (Tropic.Mag.twoMark q12 q19)) _ (@Tropic.Mag.weak q12 q38 q19 q45 q22 _
     (Tropic.spot_intro q12 q38 5 q22 31 rfl rfl) q37 _ (Tropic.spot_intro q12 q38 36 q37 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q255) q263 (Tropic.Mag.twoMark q12 q19)))) :); have q277 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q38 36 q37 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 1 q14 31 rfl rfl) q260 q264 _ (Tropic.Mag.plus _ _ _ _ q270 _ q276) (@Tropic.checked q12 q38 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q277 q165) :) :); have q280 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q38 36 q37 31 rfl rfl) q279 :); have q281 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 35))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q252 q254) (Tropic.Pack.spot (Nat.pow 31 36)) q280 :); have q282 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 32))) q251 _ q281 :); have q286 := (fun
     (q283 : Tropic.Good q12 true true q22) => have q285 := (Tropic.Step.prod_right q12 q20 q22 q23 rfl (Tropic.Step.sign_zero _ _ q284 q283) :); (Tropic.Step.cmp_link _ q45 _ _ q187 q137 q285 :) :); have q288 := (fun
     (q245 : ¬Tropic.Cmp q12 q45 q22 q2) => have q248 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) q245 :); have q249 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q247)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q248 :); (Tropic.Lin.finish q12 q38 true q22 true (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q12 q38 5 q22 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 32)) (Tropic.Pack.spot (Nat.pow 31 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 35)) (Tropic.Pack.spot (Nat.pow 31 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 36)) (Tropic.Pack.spot (Nat.pow 31 33)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 35))) (Tropic.Pack.spot (Nat.pow 31 36))))) (Tropic.Lin.plus _ _ _ _ _ q249 _ q282) 0 (@Tropic.checked q12 q38 _ 31 rfl rfl) q286 :) :); have q289 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q38 5 q22 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) (Classical.byContradiction q288) q263 (Tropic.Mag.twoMark q12 q2) :); have q294 := (fun (q172 : Tropic.Cmp q12 q45 q20 q32) =>
     have q290 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 4 q20 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 15 q32 31 rfl rfl) q172 q273 (Tropic.Mag.twoMark q12 q2) :); have q291 := (Tropic.Mag.plus _ _ _ _ q244 _
     (Tropic.Mag.plus _ _ _ _ q289 _ q290) :); have q292 := (Tropic.Mag.plus _ _ _ _ q196 _ (Tropic.Mag.plus _ _ _ _ q243 _ q291) :); have q293 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 8 q26 31 rfl rfl) _ _
     (Tropic.spot_intro q12 q38 1 q14 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@rebate z qi1 w)) q145 _ q292 (@Tropic.checked q12 q38 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q293 :) :); have q295 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q38 15 q32 31 rfl rfl) q294 :); have q296 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q171) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q295 :); have q302 := (fun
     (q299 : Tropic.Good q12 true true q20) => have q300 := (Tropic.Step.prod_sign q12 q20 q22 q23 rfl true false q299 q284 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q186) q300 :) :); have q304 := (fun
     (q170 : ¬Tropic.Promo q12 false q20 q21) => have q297 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q21 31 rfl rfl) q170 :); have q298 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 14))) (@Tropic.Lin.ofGood q12 q38 _ q20 _ _ _ q83 q84) (Tropic.Pack.spot (Nat.pow 31 0)) q297 :); (Tropic.Lin.finish q12 q38 true q20 true (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q12 q38 4 q20 31 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q296 _ q298) 0 (@Tropic.checked q12 q38 _ 31 rfl rfl) q302 :) :); have q305 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q304) :); have q306 := (Tropic.Mag.plus _ _ _ _ q267 _ (@Tropic.Mag.ofUnit q12 q38 q19 _ (@Tropic.Mag.ofMul q12 q38 q26 _ (Tropic.spot_intro q12 q38 8 q26 31 rfl rfl) q27 _
     (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl) q28 _ (Tropic.spot_intro q12 q38 10 q28 31 rfl rfl) rfl (@Tropic.Step.cmp_link q12 q45 q30 q28 (Classical.byContradiction q142) q143))) :); have q307 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q12 q38 q19 _ q188) _ q306 :); have q308 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q38 q19 _ q265 _ (@Tropic.Mag.plus q12 q38 q19 _ (Tropic.Mag.marked _ _ _ _ _ q40 q41) _ q46)) _ q307 :);
     have q309 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q38 q19 _ q268 _ (@Tropic.Mag.plus q12 q38 q19 _ (@Tropic.Mag.weak q12 q38 q19 q45 q20 _ (Tropic.spot_intro q12 q38 4 q20 31 rfl rfl) q21 _
     (Tropic.spot_intro q12 q38 0 q21 31 rfl rfl) q305 q273 (Tropic.Mag.twoMark q12 q19)) _ (@Tropic.Mag.weak q12 q38 q19 q45 q29 _ (Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) q30 _ (Tropic.spot_intro q12 q38 12 q30 31 rfl rfl)
     (Classical.byContradiction q223) q224 (Tropic.Mag.twoMark q12 q19)))) _ (@Tropic.Mag.plus q12 q38 q19 _ (@Tropic.Mag.plus q12 q38 q19 _ (@Tropic.Mag.weak q12 q38 q19 q45 q27 _ (Tropic.spot_intro q12 q38 9 q27 31 rfl rfl) q23 _
     (Tropic.spot_intro q12 q38 6 q23 31 rfl rfl) (Classical.byContradiction q237) q240 (Tropic.Mag.twoMark q12 q19)) _ (@Tropic.Mag.weak q12 q38 q19 q45 q25 _ (Tropic.spot_intro q12 q38 7 q25 31 rfl rfl) q29 _
     (Tropic.spot_intro q12 q38 11 q29 31 rfl rfl) (Classical.byContradiction q210) q117 (Tropic.Mag.twoMark q12 q19))) _ (@Tropic.Mag.plus q12 q38 q19 _ (@Tropic.Mag.weak q12 q38 q19 q45 q30 _
     (Tropic.spot_intro q12 q38 12 q30 31 rfl rfl) q28 _ (Tropic.spot_intro q12 q38 10 q28 31 rfl rfl) (Classical.byContradiction q142) q143 (Tropic.Mag.twoMark q12 q19)) _ (@Tropic.Mag.weak q12 q38 q19 q45 q22 _
     (Tropic.spot_intro q12 q38 5 q22 31 rfl rfl) q2 _ (Tropic.spot_intro q12 q38 3 q2 31 rfl rfl) (Classical.byContradiction q288) q263 (Tropic.Mag.twoMark q12 q19)))) :); have q311 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q38 0 q21 31 rfl rfl) _ _ (Tropic.spot_intro q12 q38 1 q14 31 rfl rfl) q169 (Tropic.Step.cmp_link _ q45 _ _ q305 q273) _ (Tropic.Mag.plus _ _ _ _ q308 _ q309) q310 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q311 q165) :)
   exact Classical.byContradiction q313)

end OAI.NumberTheory.RankCircuits.Square
