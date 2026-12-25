-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Track
public import OAI.NumberTheory.RankCircuits.Rectangle.SectionPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
section
variable {plain : Bool} (z : Plates plain) [SectionPage z]

theorem vx_descent {x y A} (h : z.Pass x y A) :
    Descends (z.V x) (z.V y) (z.track A) :=
  (z.vx_desc h).choose

theorem vx_view {x y A} (h : z.Pass x y A) {s} {a : z.C.Pin s z.w} (ha : a ∈ₕ (z.V x).num) :
    z.vx x y A ((z.V x).view a ha) =
      (z.V y).view (z.C.act (z.track A) a) ((z.vx_descent h).num ha) := by
  rw [(z.vx_desc h).choose_spec, Descends.hom_view]

theorem vx_one {x} (hx : z.Width x) : z.vx x x 1 = Hom.id _ := by
  ext a; induction a using Obj.El.ind
  rw [z.vx_view hx.diag, Hom.id_apply, Obj.view_eq,z.track_one,act_id,sub_self]
  exact Zone.zero_mem _

theorem vx_mul {x y w A B} (h : z.Pass y w A) (j : z.Pass x y B) :
    z.vx x w (A*B) = (z.vx y w A).comp (z.vx x y B) := by
  ext a; induction a using Obj.El.ind
  rw [z.vx_view (h.mul j), Hom.comp_apply, z.vx_view j, z.vx_view h, Obj.view_eq,
    z.track_mul h.ok j.ok, act_comp,sub_self]
  exact Zone.zero_mem _

theorem vx_add {x y A B} (h : z.Pass x y A) (j : z.Pass x y B) :
    z.vx x y (A+B) = z.vx x y A + z.vx x y B := by
  ext a; induction a using Obj.El.ind
  rw [z.vx_view (h.add j), Hom.add_apply, z.vx_view h, z.vx_view j, Obj.add_view,
    Obj.view_eq,z.track_add h.ok j.ok, act_add_map,sub_self]
  exact Zone.zero_mem _

theorem vx_neg {x y A} (h : z.Pass x y A) :
    z.vx x y (-A) = -(z.vx x y A) := by
  ext a; induction a using Obj.El.ind
  rw [z.vx_view h.neg, Hom.neg_apply, z.vx_view h, Obj.neg_view,
    Obj.view_eq, z.track_neg h.ok, act_neg_map,sub_self]
  exact Zone.zero_mem _

theorem vx_zero {x y} (h : z.Pass x y 0) :
    z.vx x y 0 = 0 := by
  ext a; induction a using Obj.El.ind
  rw [z.vx_view h, Hom.zero_apply, Obj.view_eq_zero, z.track_zero, act_zero_map]
  exact Zone.zero_mem _

theorem v_mono {x y} (hx : z.Width x) (hy : z.Width y) (h : x ≤ₐ[z.G.v] y) :
    z.v x ≤ z.v y := by
  rcases le_total x y with i|i
  · intro s a ha
    simpa only [z.track_one, act_id] using (z.vx_descent (hx.pass hy (by (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 := z.toSettings
                                                                          let q3 := Scale.v q2.sharp
                                                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                          let q7 := Tropic.Step.two q6
                                                                          let q8 := x - y
                                                                          let q9 := max q8 0
                                                                          let q10 := Tropic.Op.sub q6 q9 q8
                                                                          let q13 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3
                                                                            (fun h => Tropic.Op.sub q6 q9 (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6)) }
                                                                          have q14 := Tropic.spot_intro q6 q13 3 (Tropic.Op.sub q6 q9 (Tropic.Step.zero q6)) 7 rfl rfl
                                                                          have q15 := Tropic.spot_intro q6 q13 4 (Tropic.Step.zero q6) 7 rfl rfl
                                                                          have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) (Tropic.Op.subRow q6 q9 (Tropic.Step.zero q6))
                                                                          have q17 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                                          have q18 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                                                          have q19 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q15 (Tropic.Step.of_zero _ _ false q18)
                                                                          have q20 := Tropic.Lin.ofGood _ _ true q9 false _ _ q14 (Tropic.Op.maxY q6 q8 (Tropic.Step.zero q6))
                                                                          have q21 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 4)) q19 (Tropic.Pack.spot (Nat.pow 7 3)) q20
                                                                          have q23 := fun (q12 : ¬Tropic.Good q6 true false q9) => Tropic.Lin.finish q6 q13 true q9 false (Tropic.Pack.spot (Nat.pow 7 2))
                                                                            (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
                                                                            (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 3))))
                                                                            (Tropic.Lin.plus _ _ _ _ _ q17 _ q21) 0 (@Tropic.checked q6 q13 _ 7 rfl rfl) q12
                                                                          have q25 := fun (q11 : Tropic.Promo q6 false q8 q9) => Tropic.Step.promo_sign _ _ _ _ q11 (Classical.byContradiction q23)
                                                                          have q26 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) q25
                                                                          let q35 := Tropic.Step.one q6
                                                                          let q37 := q2.bar
                                                                          have q38 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q37 q35) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                          have q39 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q37 q35 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q38)
                                                                          have q42 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q15 (Tropic.Step.of_zero _ _ true q18)
                                                                          have q67 := fun (q1 : ¬AlmostLE q3 x y) => have q36 := (fun (q34 : ¬Tropic.Cmp q6 q3 q35 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :);
                                                                            have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q39 :); have q50 := (fun (q47 : Tropic.Good q6 true true q9) =>
                                                                            have q48 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q23) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q39 q48 :) :);
                                                                            have q52 := (fun (q41 : ¬Tropic.Good q6 false false q10) => have q43 := (Tropic.Op.maxComp q6 q8 (Tropic.Step.zero q6) q41 :); have q44 := (Tropic.Step.of_zero _
                                                                            (Tropic.Op.sub q6 q9 (Tropic.Step.zero q6)) true q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) q42
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q14 q44) :); have q46 := (Tropic.Lin.plus _ _ _ _ _
                                                                            (@Tropic.Lin.ofZero q6 q13 _ q9 _ q16) _ q45 :); (Tropic.Lin.finish q6 q13 true q9 true (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl)
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q46 0
                                                                            (@Tropic.checked q6 q13 _ 7 rfl rfl) q50 :) :); have q54 := (fun (q33 : Tropic.Cmp q6 q7 q9 q10) => Tropic.Step.cmp_link _ _ _ _ q33 q40
                                                                            (Classical.byContradiction q52) :); have q55 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) q54 :); have q59 := (fun
                                                                            (q31 : ¬Tropic.Cmp q6 q7 q9 q8) => have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q13 1 q8 7 rfl rfl) q31 :);
                                                                            have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q55 :);
                                                                            have q57 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q9 _ (@Tropic.Lin.radd q6 q13 q10 _ (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) q8 _
                                                                            (@Tropic.spot_intro q6 q13 1 q8 7 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) (@Tropic.Op.subRow q6 q9 q8))) _ q56 :); (Tropic.Lin.finish _ _ _ _ true _
                                                                            (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) _ q57 0 (@Tropic.checked q6 q13 _ 7 rfl rfl) q40 :) :); have q62 := (fun (q30 : Tropic.Good q6 true false q8) =>
                                                                            have q60 := (Tropic.Step.sign_zero _ _ q30 (@Iff.mp _ _ (@Tropic.Op.leSub q6 x y) i) :); (Tropic.Step.cmp_link _ _ _ _
                                                                            (Classical.byContradiction q59) q40 q60 :) :); have q64 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q10) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                            (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) q4 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q26 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 7 0))) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q8 _ (@Tropic.Lin.radd q6 _ q10 _
                                                                            (@Tropic.spot_intro q6 _ 0 q10 7 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 1 q8 7 rfl rfl) q9 _ (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl)
                                                                            (@Tropic.Op.subRow q6 q9 q8))) _ q28 :); (Tropic.Lin.finish q6 q13 true q8 false (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q8 7 rfl rfl)
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q29 0
                                                                            (@Tropic.checked q6 q13 _ 7 rfl rfl) q62 :) :); have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q40 :);
                                                                            (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q65 (Classical.byContradiction q52) :)
                                                                          exact Classical.byContradiction q67)))).num ha
  have r : z.v y ≤ z.v x := by
    intro s a ha
    simpa only [z.track_one, act_id] using (z.vx_descent (hy.pass hx (by (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 := z.toSettings
                                                                          let q3 := Scale.v q2.sharp
                                                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                          let q7 := Tropic.Step.two q6
                                                                          let q8 := y - x
                                                                          let q9 := max q8 0
                                                                          let q10 := Tropic.Op.sub q6 q9 q8
                                                                          let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3
                                                                            (fun h => Tropic.Op.sub q6 q9 (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6)) }
                                                                          have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) _ _
                                                                            (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Op.subRow q6 q9 q8)
                                                                          have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 11 rfl rfl) q9 _
                                                                            (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (@Tropic.Op.subRow q6 q9 _))
                                                                          have q14 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                                                          have q15 := Tropic.spot_intro q6 q11 4 (Tropic.Step.zero q6) 11 rfl rfl
                                                                          have q16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                                                          have q17 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q15 (Tropic.Step.of_zero _ _ false q16)
                                                                          have q18 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.spot (Nat.pow 11 4)) q17
                                                                          have q20 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) (Tropic.Op.maxY q6 q8 (Tropic.Step.zero q6))
                                                                          let q27 := Tropic.Step.one q6
                                                                          let q29 := q2.bar
                                                                          have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q29 q27) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                          have q31 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q29 q27 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q30)
                                                                          have q54 := fun (q1 : ¬AlmostLE q3 y x) => have q28 := (fun (q26 : ¬Tropic.Cmp q6 q3 q27 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :);
                                                                            have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q31 :); have q39 := (fun (q33 : ¬Tropic.Good q6 false false q10) =>
                                                                            have q34 := (Tropic.Op.maxComp q6 q8 (Tropic.Step.zero q6) q33 :); have q35 := (Tropic.Lin.ofGood _ _ false q9 true _ _
                                                                            (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                            (Tropic.Lin.ofGood _ _ false q9 true _ _ q15 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _
                                                                            (@Tropic.Lin.ofZero q6 q11 _ q9 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ q15 q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl)
                                                                            (@Tropic.Op.subRow q6 q9 _))) _ q36 :); (Tropic.Lin.finish q6 q11 false q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl)
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q37 0
                                                                            (@Tropic.checked q6 q11 _ 11 rfl rfl) q32 :) :); have q41 := (fun (q25 : Tropic.Cmp q6 q7 q9 q10) => Tropic.Step.cmp_link _ _ _ _ q25 q32
                                                                            (Classical.byContradiction q39) :); have q42 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q41 :); have q46 := (fun
                                                                            (q23 : ¬Tropic.Cmp q6 q7 q9 q8) => have q24 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) q23 :);
                                                                            have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q42 :);
                                                                            have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _ q12) _ q43 :); (Tropic.Lin.finish _ _ _ _ true _
                                                                            (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) _ q44 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q32 :) :); have q49 := (fun (q22 : Tropic.Good q6 true false q8) =>
                                                                            have q47 := (Tropic.Step.sign_zero _ _ q22 (@Iff.mp _ _ (@Tropic.Op.leSub q6 y x) i) :); (Tropic.Step.cmp_link _ _ _ _
                                                                            (Classical.byContradiction q46) q32 q47 :) :); have q51 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q10) => have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                            (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q4 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q19 (Tropic.Pack.spot
                                                                            (Nat.pow 11 3)) q20 :); (Tropic.Lin.finish q6 q11 true q8 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                                            (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q49 :) :);
                                                                            have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q32 :);
                                                                            (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q52 (Classical.byContradiction q39) :)
                                                                          exact Classical.byContradiction q54)))).num ha
  apply le_of_eq; symm
  refine Zone.eq_of_le_of_dim_ge r ?_
  rw [← sub_le_sub_iff_right z.den.dim]
  change (z.V x).dim ≤ (z.V y).dim
  rw [z.dim_V_mass hx,z.dim_V_mass hy]
  exact mul_le_mul_of_nonneg_left (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toSettings
                                       let q3 := q2.G
                                       let q4 := Scale.res q3 x
                                       let q5 := Scale.res q3 y
                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                       let q8 := q2.bar
                                       let q9 := Tropic.Step.one q7
                                       have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                       let q11 := Scale.v q2.r
                                       have q12 := Tropic.Step.cmp_link q7 q11 q8 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                       let q13 := Scale.v q2.h
                                       let q14 := Scale.v q3
                                       let q15 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v (Params.d z.toParams)) q11) q13) q14
                                       have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q15)
                                       have q17 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16)
                                       let q18 := Scale.R.val q4
                                       let q19 := x - q18
                                       let q20 := Scale.R.val q5
                                       let q21 := Tropic.Op.sub q7 q18 q20
                                       let q22 := max (x - y) 0
                                       let q23 := y - q20
                                       let q24 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q8) (Tropic.fork q7 2 (fun h => q13) fun h =>
                                                                          Tropic.Step.cost q7 q13)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q14) fun h => Tropic.Step.cost q7 q14) (Tropic.fork q7 6 (fun h => x) fun h => q19)))
                                                                          (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q21) fun h => q20) (Tropic.fork q7 10 (fun h => q18) fun h => x - y)) (Tropic.fork q7 13
                                         (Tropic.fork q7 12 (fun h => y) fun h => Tropic.Op.sub q7 q22 (x - y)) (Tropic.fork q7 14 (fun h => q22) fun h => q23))) }
                                       have q25 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q9 21 rfl rfl) (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10) q17
                                       have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q12 _ q25
                                         (@Tropic.checked q7 q24 _ 21 rfl rfl)
                                       have q27 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                       have q28 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q13 q9) (@Iff.refl _) (And.left (And.right q27))
                                       have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q24 0 q9 21 rfl rfl)
                                       have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q29) _ (@Tropic.Mag.plus q7 q24 q15 _ (@Tropic.Mag.marked q7 q24 q15 q13 _ (@Tropic.spot_intro q7 q24 3 _ 21 rfl rfl)
                                         (@Tropic.Mag.rightMark q7 q15 _ q13 q16)) _ (@Tropic.Mag.weak q7 q24 q15 _ q13 _ (Tropic.spot_intro q7 q24 2 q13 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 3 _ 21 rfl rfl)
                                         (@Tropic.Step.cost_lb q7 q13) (@Tropic.Step.cmp_z q7 q11 q13 q9 q28) (@Tropic.Mag.twoMark q7 q15)))
                                       have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q7 q24 2 q13 21 rfl rfl) q28 q12 _ q30 (@Tropic.checked q7 q24 _ 21 rfl rfl)
                                       have q32 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q24 5 _ 21 rfl rfl) (@Tropic.Mag.rightMark q7 q15 _ q14 (Tropic.Mag.rootMark q7 q15))
                                       have q33 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q14 q9) (@Iff.refl _) (@And.right _ _ (And.right q27))
                                       have q34 := Tropic.spot_intro q7 q24 5 (Tropic.Step.cost q7 q14) 21 rfl rfl
                                       let q35 := Tropic.Step.two q7
                                       have q36 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 4 q14 21 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q7 q15)
                                       have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q29) _ (Tropic.Mag.plus _ _ _ _ q32 _ q36)
                                       have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q7 q24 4 q14 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                         (And.right q27))) q12 _ q37 (@Tropic.checked q7 q24 _ 21 rfl rfl)
                                       have q39 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q31) q38
                                       have q43 := Tropic.Lin.radd q7 q24 (x - y) (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q7 q24 11 (x - y) 21 rfl rfl) y (Tropic.Pack.spot (Nat.pow 21 12))
                                         (Tropic.spot_intro q7 q24 12 y 21 rfl rfl) x (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro q7 q24 6 x 21 rfl rfl) (Tropic.Op.subRow q7 x y)
                                       have q44 := Tropic.Lin.radd q7 q24 q21 (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.spot_intro q7 q24 8 q21 21 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 21 9))
                                         (Tropic.spot_intro q7 q24 9 q20 21 rfl rfl) q18 (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q7 q24 10 q18 21 rfl rfl) (Tropic.Op.subRow q7 q18 q20)
                                       have q45 := Tropic.Lin.rzNeg q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) q44
                                       have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 15 q23 21 rfl rfl) _ _ (Tropic.spot_intro q7 q24 9 q20 21 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 y 21 rfl rfl)
                                         (Tropic.Op.subRow q7 y q20)
                                       have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q19 _ (Tropic.spot_intro q7 q24 7 q19 21 rfl rfl) q18 _ (Tropic.spot_intro q7 q24 10 q18 21 rfl rfl) x _
                                         (Tropic.spot_intro q7 q24 6 x 21 rfl rfl) (@Tropic.Op.subRow q7 x q18))) _ q46
                                       have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 13 _ 21 rfl rfl) _ _ (Tropic.spot_intro q7 q24 11 (x - y) 21 rfl rfl) q22 _
                                         (@Tropic.spot_intro q7 q24 14 q22 21 rfl rfl) (@Tropic.Op.subRow q7 q22 _))) _ q47
                                       have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q43) _ q48
                                       have q73 := fun (q71 : ¬Tropic.Cmp q7 q14 y q9) => have q72 := (Tropic.Mag.joinOut _ _ _ _ q39 (@Tropic.Mag.forceOut q7 q24 q15 q14 q9 _ (Tropic.spot_intro q7 q24 0 q9 21 rfl rfl) y _
                                         (Tropic.spot_intro q7 q24 12 y 21 rfl rfl) q71 q12 _ (@Tropic.Mag.weak q7 q24 q15 _ y _ (Tropic.spot_intro q7 q24 12 y 21 rfl rfl) q9 _ (Tropic.spot_intro q7 q24 0 q9 21 rfl rfl) (@And.right _ _ hy)
                                         (@Tropic.Step.cmp_z q7 q14 y q9 q71) (@Tropic.Mag.leftMark q7 q15 _ q11 (Tropic.Mag.leftMark _ _ _ _ q16))) (@Tropic.checked q7 q24 _ 21 rfl rfl)) :); (Tropic.Mag.finish _ _ q72 :)
                                       have q74 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 y) (Classical.byContradiction q73)
                                       have q75 := @Iff.mp _ (¬Tropic.Cmp q7 q14 q9 q23) (@Iff.refl _) q74
                                       have q81 := Tropic.spot_intro q7 q24 13 (Tropic.Op.sub q7 q22 (x - y)) 21 rfl rfl
                                       have q82 := Tropic.Lin.ofGood _ _ true q21 false _ _ q81 (Tropic.Op.maxX q7 (x - y) (Tropic.Step.zero q7))
                                       have q96 := fun (q1 : ¬q4 ≤ q5) => have q53 := (fun (q51 : Tropic.Good q7 false false q21) => have q52 := (@Iff.mpr _ (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 q18 q20)
                                         (Tropic.Step.of_zero _ _ true q51) :); (q1 (Iff.mpr (@RTrop.le q3 q4 q5) q52) :) :); have q59 := (fun (q56 : q18 = q20) => have q57 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                                         (@Tropic.Op.eqSub q7 q18 q20) q56) :); have q58 := (@Iff.mpr _ (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 q18 q20) q57 :); (q1 (Iff.mpr (@RTrop.le q3 q4 q5) q58) :) :);
                                         have q60 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q4 q5) (Iff.mpr (@Iff.refl _) q59) :); have q62 := (fun (q55 : ¬Tropic.Cmp q7 q14 q9 q21) => @Iff.mp _ (¬¬Grow q14 1 (q18 - q20)) (@Iff.refl _) q60
                                         (@Iff.mpr _ _ (@Iff.refl _) q55) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q7 q24 8 q21 21 rfl rfl)
                                         (Classical.byContradiction q62) q12 (Tropic.Mag.rootMark q7 q14) :); have q66 := (fun (q50 : Tropic.Promo q7 true q21 q22) => have q54 := (Tropic.Step.cmp_link _ q35 _ _
                                         (Tropic.Step.promo_cmp _ _ _ _ q50) q53 :); have q64 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 8 q21 21 rfl rfl) _ _ (Tropic.spot_intro q7 q24 14 q22 21 rfl rfl)
                                         (Tropic.Step.promo_cmp _ _ _ _ q50) q53 (Tropic.Mag.twoMark q7 q14) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 14 q22 21 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q24 0 q9 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q54 _ (Tropic.Mag.plus _ _ _ _ q63 _ q64) (@Tropic.checked q7 q24 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :);
                                         have q67 := (Tropic.Lin.ofNotPromo q7 q24 q21 true q22 (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.spot_intro q7 q24 14 q22 21 rfl rfl) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ _
                                         (Tropic.Lin.ofZero _ _ true q21 _ q49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) q67 :); have q78 := (fun (q70 : Tropic.Promo q7 true q21 q23) =>
                                         have q76 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q70) q53 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 15 q23 21 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q24 0 q9 21 rfl rfl) q75 q76 _ (@Tropic.Mag.plus q7 q24 q14 _ q63 _ (@Tropic.Mag.weak q7 q24 q14 q35 q21 _ (Tropic.spot_intro q7 q24 8 q21 21 rfl rfl) q23 _
                                         (Tropic.spot_intro q7 q24 15 q23 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q70) q53 (Tropic.Mag.twoMark q7 q14))) (@Tropic.checked q7 q24 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :);
                                         have q79 := (Tropic.Lin.ofNotPromo q7 q24 q21 true q23 (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.spot_intro q7 q24 15 q23 21 rfl rfl) q78 :); have q86 := (fun (q84 : Tropic.Good q7 true true q21) =>
                                         q1 (@Iff.mpr _ _ (@RTrop.le q3 q4 q5) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q18 q20) q84)) :); have q88 := (fun (q42 : ¬Tropic.Promo q7 false q21 q19) => have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                         (Tropic.spot_intro q7 q24 7 q19 21 rfl rfl) q42 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 7)) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) q79 :);
                                         have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 13)) q82 _ q80 :); (Tropic.Lin.finish q7 q24 true q21 true (Tropic.Pack.spot (Nat.pow 21 8))
                                         (Tropic.spot_intro q7 q24 8 q21 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot
                                         (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot
                                         (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot
                                         (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 21 12))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q83) 0 (@Tropic.checked q7 q24 _ 21 rfl rfl) q86 :) :); have q89 := (Tropic.Step.promo_cmp _ _ _ _
                                         (Classical.byContradiction q88) :); have q91 := (fun (q41 : ¬Tropic.Cmp q7 q14 q9 q19) => have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q19 21 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q24 0 q9 21 rfl rfl) q41 (Tropic.Step.cmp_link _ q35 _ _ q89 q53) _ (@Tropic.Mag.plus q7 q24 q14 _ q63 _ (@Tropic.Mag.weak q7 q24 q14 q35 q21 _
                                         (Tropic.spot_intro q7 q24 8 q21 21 rfl rfl) q19 _ (Tropic.spot_intro q7 q24 7 q19 21 rfl rfl) q89 q53 (Tropic.Mag.twoMark q7 q14))) (@Tropic.checked q7 q24 _ 21 rfl rfl) :);
                                         (Tropic.Mag.finish _ _ q90 :) :); have q93 := (fun (q40 : Tropic.Cmp q7 q14 x q9) => @Iff.mp _ (¬Tropic.Cmp q7 q14 q9 q19) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) q40)
                                         (Classical.byContradiction q91) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q7 q24 6 x 21 rfl rfl) q93 q12 _
                                         (@Tropic.Mag.weak q7 q24 q15 _ x _ (Tropic.spot_intro q7 q24 6 x 21 rfl rfl) q9 _ (Tropic.spot_intro q7 q24 0 q9 21 rfl rfl) (@And.right _ _ hx) (@Tropic.Step.cmp_z q7 q14 x q9 q93)
                                         (@Tropic.Mag.leftMark q7 q15 _ q11 (Tropic.Mag.leftMark _ _ _ _ q16))) (@Tropic.checked q7 q24 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q94) :)
                                       exact Classical.byContradiction q96)) z.unit_nonneg

theorem v_eq {x y} (hx : z.Width x) (hy : z.Width y) (h : x =ₐ[z.G.v] y) :
    z.v x = z.v y :=
  le_antisymm (z.v_mono hx hy (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := z.toSettings
                                   let q3 := Scale.v q2.G
                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                   let q7 := Tropic.Step.two q6
                                   let q8 := x - y
                                   let q9 := max q8 0
                                   let q10 := Tropic.Op.sub q6 q9 q8
                                   let q13 := Tropic.Step.one q6
                                   let q15 := q2.bar
                                   have q16 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q15 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                   have q17 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q15 q13 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q16)
                                   let q19 := Tropic.Step.zero q6
                                   let q20 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q9 q19) (Tropic.fork q6 1 (fun h => q19) fun h => q9)) (Tropic.fork q6 3 (fun h => q10)
                                     (Tropic.fork q6 4 (fun h => q8) fun h => q13)) }
                                   have q21 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q13 q8) (@Iff.refl _) h
                                   have q24 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                   have q34 := Tropic.spot_intro q6 q20 0 (Tropic.Op.sub q6 q9 q19) 7 rfl rfl
                                   have q36 := Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q6 q20 1 q19 7 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q19)
                                   have q38 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.radd q6 q20 _ _ q34 q19 _ (Tropic.spot_intro q6 q20 1 q19 7 rfl rfl) q9 _ (Tropic.spot_intro q6 q20 2 q9 7 rfl rfl) (@Tropic.Op.subRow q6 q9 q19))
                                   have q40 := fun (q1 : ¬AlmostLE q3 x y) => have q14 := (fun (q12 : ¬Tropic.Cmp q6 q3 q13 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :); have q18 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q14) q17 :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 5 q13 7 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q9 7 rfl rfl)
                                     (Classical.byContradiction q14) q17 (Tropic.Mag.rootMark q6 q3) :); have q26 := (fun (q11 : Tropic.Cmp q6 q7 q9 q8) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _
                                     (Tropic.spot_intro q6 q20 2 q9 7 rfl rfl) _ _ (Tropic.spot_intro q6 q20 4 q8 7 rfl rfl) q11 q18 (Tropic.Mag.twoMark q6 q3) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (Tropic.spot_intro q6 q20 4 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 q13 7 rfl rfl) q21 (Tropic.Step.cmp_link _ _ _ _ q11 q18) _ (Tropic.Mag.plus _ _ _ _ q22 _ q23) q24 :);
                                     (Tropic.Mag.finish _ _ q25 :) :); have q27 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q20 4 q8 7 rfl rfl) q26 :); have q32 := (fun (q4 : ¬Tropic.Cmp q6 q7 q9 q10) =>
                                     have q28 := (Tropic.Lin.ofSmall q6 q20 false q9 true q10 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q6 q20 3 q10 7 rfl rfl) q4 :); have q29 := (Tropic.Lin.plus q6 q20 false q9 (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 7 4))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q9 _ (@Tropic.Lin.radd q6 _ q10 _
                                     (@Tropic.spot_intro q6 _ 3 q10 7 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 4 q8 7 rfl rfl) q9 _ (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) (@Tropic.Op.subRow q6 q9 q8))) _ q29 :);
                                     (Tropic.Lin.finish q6 q20 false q9 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                                     (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 7 3))))) q30 0 (@Tropic.checked q6 q20 _ 7 rfl rfl) q18 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q18 :);
                                     have q35 := (Tropic.Lin.ofGood _ _ false q9 true _ _ q34 (Tropic.Op.maxComp q6 q8 q19 q33) :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q36
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q35 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q38 _ q37) 0
                                                                                                    (@Tropic.checked q6 q20 _ 7 rfl rfl) q18 :)
                                   exact Classical.byContradiction q40))) (z.v_mono hy hx (by (set_option backward.isDefEq.respectTransparency false in
                                                                                               let q2 := z.toSettings
                                                                                               let q3 := Scale.v q2.G
                                                                                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                               let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                               let q7 := Tropic.Step.two q6
                                                                                               let q8 := max (y - x) 0
                                                                                               let q9 := Tropic.Step.one q6
                                                                                               let q10 := Tropic.Op.sub q6 q8 (y - x)
                                                                                               let q11 := Tropic.Step.zero q6
                                                                                               let q12 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => x - y) fun h => q9)
                                                                                                                                  (Tropic.fork q6 2 (fun h => q8) fun h => y - x)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => x) fun h => y)
                                                                                                 (Tropic.fork q6 6 (fun h => q10) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q8 q11) fun h => q11))) }
                                                                                               have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 6 q10 13 rfl rfl) _ _ (Tropic.spot_intro q6 q12 3 (y - x) 13 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q6 q12 2 q8 13 rfl rfl) (Tropic.Op.subRow q6 q8 (y - x))
                                                                                               have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 0 (x - y) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q12 5 y 13 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q6 q12 4 x 13 rfl rfl) (Tropic.Op.subRow q6 x y)
                                                                                               have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                                                               have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 13 rfl rfl) x _
                                                                                                 (@Tropic.spot_intro q6 _ 4 x 13 rfl rfl) y _ (@Tropic.spot_intro q6 _ 5 y 13 rfl rfl) (@Tropic.Op.subRow q6 y x))) _ q15
                                                                                               let q20 := q2.bar
                                                                                               have q21 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q20 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                               have q22 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q20 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q21)
                                                                                               have q25 := Tropic.Lin.ofGood _ _ false q8 true _ _ (Tropic.spot_intro q6 q12 8 q11 13 rfl rfl) rfl
                                                                                               have q40 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q9 (x - y)) (@Iff.refl _) h
                                                                                               have q43 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                                                                                               have q45 := fun (q1 : ¬AlmostLE q3 y x) => have q19 := (fun (q18 : ¬Tropic.Cmp q6 q3 q9 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :);
                                                                                                 have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 :); have q30 := (fun (q24 : ¬Tropic.Good q6 false false q10) =>
                                                                                                 have q26 := (Tropic.Lin.ofGood _ _ false q8 true _ _ (@Tropic.spot_intro q6 q12 7 _ 13 rfl rfl) (Tropic.Op.maxComp q6 (y - x) q11 q24) :);
                                                                                                 have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q25 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 13 7))) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ q8 _ (@Tropic.Lin.radd q6 q12 _ _
                                                                                                 (@Tropic.spot_intro q6 q12 7 _ 13 rfl rfl) q11 _ (@Tropic.spot_intro q6 q12 8 q11 13 rfl rfl) q8 _ (Tropic.spot_intro q6 q12 2 q8 13 rfl rfl)
                                                                                                 (@Tropic.Op.subRow q6 q8 q11))) _ q27 :); (Tropic.Lin.finish q6 q12 false q8 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                                                                 (Tropic.spot_intro q6 q12 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7))
                                                                                                 (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) q28 0 (@Tropic.checked q6 q12 _ 13 rfl rfl) q23 :) :); have q32 := (fun
                                                                                                 (q17 : Tropic.Cmp q6 q7 q8 q10) => Tropic.Step.cmp_link _ _ _ _ q17 q23 (Classical.byContradiction q30) :);
                                                                                                 have q33 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q12 6 q10 13 rfl rfl) q32 :); have q38 := (fun
                                                                                                 (q4 : ¬Tropic.Cmp q6 q7 q8 (x - y)) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q12 0
                                                                                                 (x - y) 13 rfl rfl) q4 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q33 (Tropic.Pack.spot
                                                                                                 (Nat.pow 13 0)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q16) _ q35 :);
                                                                                                 (Tropic.Lin.finish q6 q12 false q8 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q6 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6))
                                                                                                 (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 0)))) q36 0 (@Tropic.checked q6 q12 _ 13 rfl rfl) q23 :) :);
                                                                                                 have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q23 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q6 q12 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q8 13 rfl rfl) (Classical.byContradiction q19) q22
                                                                                                 (Tropic.Mag.rootMark q6 q3) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 2 q8 13 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q6 q12 0 (x - y) 13 rfl rfl) (Classical.byContradiction q38) q23 (Tropic.Mag.twoMark q6 q3) :);
                                                                                                 have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 (x - y) 13 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q6 q12 1 q9 13 rfl rfl) q40 q39 _ (Tropic.Mag.plus _ _ _ _ q41 _ q42) q43 :); (Tropic.Mag.finish _ _ q44 :)
                                                                                               exact Classical.byContradiction q45)))

theorem vx_inc_inj {x y} (h : z.Pass x y 1) : (z.vx x y 1).Injective := by
  intro _ a b e
  induction a using Obj.El.ind; induction b using Obj.El.ind
  rw [z.vx_view h,z.vx_view h,Obj.view_eq,z.track_one,act_id,act_id] at e
  exact Obj.view_eq.mpr e

variable {p : HPrime} (hp : z.Has p)
include hp

theorem vy₂_descent {x y A} (h : z.Pass x y A) :
    Descends (z.V₂ x p) (z.V₂ y p) (z.track A) :=
  (z.vy₂_desc hp h).choose

theorem vy₂_view {x y A} (h : z.Pass x y A) {s} {a : z.H.Pin s z.w} (ha : a ∈ₕ (z.V₂ x p).num) :
    z.vy₂ p x y A ((z.V₂ x p).view a ha) =
      (z.V₂ y p).view (z.H.act (z.track A) a) ((z.vy₂_descent hp h).num ha) := by
  rw [(z.vy₂_desc hp h).choose_spec, Descends.hom_view]

theorem vy₂_one {x} (hx : z.Width x) : z.vy₂ p x x 1 = Hom.id _ := by
  ext a; induction a using Obj.El.ind
  rw [z.vy₂_view hp hx.diag, Hom.id_apply, Obj.view_eq,z.track_one,act_id,sub_self]
  exact Zone.zero_mem _

theorem vy₂_mul {x y w A B} (h : z.Pass y w A) (j : z.Pass x y B) :
    z.vy₂ p x w (A*B) = (z.vy₂ p y w A).comp (z.vy₂ p x y B) := by
  ext a; induction a using Obj.El.ind
  rw [z.vy₂_view hp (h.mul j), Hom.comp_apply, z.vy₂_view hp j, z.vy₂_view hp h, Obj.view_eq,
    z.track_mul h.ok j.ok, act_comp,sub_self]
  exact Zone.zero_mem _

theorem vy₂_add {x y A B} (h : z.Pass x y A) (j : z.Pass x y B) :
    z.vy₂ p x y (A+B) = z.vy₂ p x y A + z.vy₂ p x y B := by
  ext a; induction a using Obj.El.ind
  rw [z.vy₂_view hp (h.add j), Hom.add_apply, z.vy₂_view hp h, z.vy₂_view hp j, Obj.add_view,
    Obj.view_eq,z.track_add h.ok j.ok, act_add_map,sub_self]
  exact Zone.zero_mem _

theorem vy₂_neg {x y A} (h : z.Pass x y A) :
    z.vy₂ p x y (-A) = -(z.vy₂ p x y A) := by
  ext a; induction a using Obj.El.ind
  rw [z.vy₂_view hp h.neg, Hom.neg_apply, z.vy₂_view hp h, Obj.neg_view,
    Obj.view_eq, z.track_neg h.ok, act_neg_map,sub_self]
  exact Zone.zero_mem _

theorem vy₂_zero {x y} (h : z.Pass x y 0) :
    z.vy₂ p x y 0 = 0 := by
  ext a; induction a using Obj.El.ind
  rw [z.vy₂_view hp h, Hom.zero_apply, Obj.view_eq_zero, z.track_zero, act_zero_map]
  exact Zone.zero_mem _

end

variable (z : Plates true) [SectionPage z]

theorem dim_v_mass {x} (h : z.Width x) :
    (z.v x).dim = z.unit * z.G.res x :=
  (Zone.dim_obj _).symm.trans (z.dim_V_mass h)

theorem vx_wire {x y A} (h : z.Pass x y A) :
    ∃ e : (z.v x).image (z.track A) ≤ (z.v y),
      z.vx x y A = (z.v x).map (z.v y) (z.track A) e :=
  ⟨(z.vx_descent h).num_image,(z.vx_desc h).choose_spec⟩

theorem vx_val {x y A} (h : z.Pass x y A)
    {s} (a : (z.v x).obj.El s) :
    (z.v y).val (z.vx x y A a) = z.C.act (z.track A) ((z.v x).val a) := by
  obtain ⟨_,eq⟩ := z.vx_wire h
  rw [eq, Zone.val_map]

variable {p : HPrime} (hp : z.Has p)
include hp

theorem vy₂_wire {x y A} (h : z.Pass x y A) :
    ∃ e : (z.red₂ p (z.v x)).image (z.track A) ≤ (z.red₂ p (z.v y)),
      z.vy₂ p x y A = (z.red₂ p (z.v x)).map (z.red₂ p (z.v y)) (z.track A) e :=
  ⟨(z.vy₂_descent hp h).num_image,(z.vy₂_desc hp h).choose_spec⟩

theorem vy₂_val {x y A} (h : z.Pass x y A)
    {s} (a : (z.red₂ p (z.v x)).obj.El s) :
    (z.red₂ p (z.v y)).val (z.vy₂ p x y A a) = z.H.act (z.track A) ((z.red₂ p (z.v x)).val a) := by
  obtain ⟨_,eq⟩ := z.vy₂_wire hp h
  rw [eq, Zone.val_map]

end Plates
end OAI.NumberTheory.RankCircuits.Square
