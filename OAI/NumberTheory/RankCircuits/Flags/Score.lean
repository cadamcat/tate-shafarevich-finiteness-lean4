-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Pair

/-!
# Raw cone algebra and Lipschitz bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth Tally
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable (X Y : V.Flag) {a b : ℝˢ} {ma : G.Mod a} {mb : G.Mod b}

theorem plus_comm : X + Y = Y + X := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.add y).eq_iff (y.add x)]
  intro i _; simp [add_comm]

@[simp] theorem zero_plus : (0 : V.Flag) + X = X := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(F.zero.add x).eq_iff (x)]
  intro i _; simp

@[simp] theorem plus_const : X + (V.const a ma) = X.shift a ma := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.add (F.const a ma)).eq_iff (x.shift a ma)]
  intro i _; simp

@[simp] theorem shift_zero : X.shift (ma := by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                     have q5 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                                     exact Classical.byContradiction q5)) 0 = X := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.shift (ma := by (set_option backward.isDefEq.respectTransparency false in
               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
               have q5 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
               exact Classical.byContradiction q5)) 0).eq_iff (x)]
  intro i _; simp

@[simp] theorem zero_shift : (0 : V.Flag).shift a ma = V.const a ma := by
  obtain ⟨F,x,_⟩ := (0 : V.Flag).ordered_frame
  rw [(F.zero.shift a ma).eq_iff (F.const a ma)]
  intro i _; simp

@[simp] theorem const_shift : (V.const a ma).shift b mb = V.const (a+b) (ma.add mb) := by
  obtain ⟨F,x,_⟩ := (0 : V.Flag).ordered_frame
  rw [((F.const a ma).shift b mb).eq_iff (F.const (a+b) (ma.add mb))]
  intro i _; simp

@[simp] theorem shift_shift : (X.shift a ma).shift b mb = X.shift (a+b) (ma.add mb) := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [((x.shift a ma).shift b mb).eq_iff (x.shift (a+b) (ma.add mb))]
  intro i _; simp [add_assoc]

theorem shift_add : (X.shift a ma) + Y = (X + Y).shift a ma := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [((x.shift a ma).add y).eq_iff ((x.add y).shift a ma)]
  intro i _; simp; ring

@[simp] theorem scale_one : X.scale (ma := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                    let q4 := Tropic.Step.one q3
                                    let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                    have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3
                                      (Scale.v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                    exact Classical.byContradiction q7)) 1 = X := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.scale (ma := by (set_option backward.isDefEq.respectTransparency false in
               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
               let q4 := Tropic.Step.one q3
               let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
               have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3 (Scale.v G) q4 q4 q1) _
                 (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
               exact Classical.byContradiction q7)) 1).eq_iff (x)]
  intro i _; simp

@[simp] theorem scale_zero : X.scale (ma := by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                     have q5 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                                     exact Classical.byContradiction q5)) 0 = (0 : V.Flag) := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.scale (ma := by (set_option backward.isDefEq.respectTransparency false in
               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
               have q5 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
               exact Classical.byContradiction q5)) 0).eq_iff (F.zero)]
  intro i _; simp

@[simp] theorem zero_scale : (0 : V.Flag).scale a ma = (0 : V.Flag) := by
  obtain ⟨F,x,_⟩ := (0 : V.Flag).ordered_frame
  rw [(F.zero.scale a ma).eq_iff (F.zero)]
  intro i _; simp

@[simp] theorem const_scale :
    (V.const b mb).scale a ma = V.const (max a 0 * b) ((ma.max G.mod_zero).mul mb) := by
  obtain ⟨F,x,_⟩ := (0 : V.Flag).ordered_frame
  rw [((F.const b mb).scale a ma).eq_iff (F.const (max a 0 * b) ((ma.max G.mod_zero).mul mb))]
  intro i _; simp

theorem scale_add : (X + Y).scale a ma = (X.scale a ma) + (Y.scale a ma) := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [((x.add y).scale a ma).eq_iff ((x.scale a ma).add (y.scale a ma))]
  intro i _; simp [mul_add]

@[simp] theorem seg_zero : X.seg Y 0 = X := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.seg y 0).eq_iff (x)]
  intro i _; simp

@[simp] theorem seg_one : X.seg Y 1 = Y := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.seg y 1).eq_iff (y)]
  intro i _; simp

@[simp] theorem seg_self (t) : X.seg X t = X := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.seg x t).eq_iff (x)]
  intro i _; simp; ring

theorem seg_comm (t) : X.seg Y t = Y.seg X (1-t) := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.seg y t).eq_iff (y.seg x (1-t))]
  intro i _; simp; rw [show min (max (1-t) 0) 1 = 1 - min (max t 0) 1 by (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 := 1 - t
                                                                          let q3 := max q2 0
                                                                          let q4 := min q3 1
                                                                          let q5 := max t 0
                                                                          let q6 := min q5 1
                                                                          have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                          let q10 := Tropic.Step.two q9
                                                                          let q11 := Tropic.Step.zero q9
                                                                          let q12 := Tropic.Op.sub q9 q3 q11
                                                                          let q13 := Tropic.Step.one q9
                                                                          let q14 := Tropic.Op.sub q9 q13 q6
                                                                          let q15 := Tropic.Op.sub q9 q3 q2
                                                                          let q16 := Tropic.Op.sub q9 q5 t
                                                                          let q17 := Tropic.Op.sub q9 q5 q6
                                                                          let q18 := Tropic.Op.sub q9 q3 q4
                                                                          let q19 := Tropic.Op.sub q9 q13 q4
                                                                          let q20 := Tropic.Op.sub q9 q4 q14
                                                                          let q21 := Tropic.Op.sub q9 q5 q11
                                                                          let q22 : (Tropic.Basis q9) := { base := 27, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q2) fun h => t) (Tropic.fork q9 2
                                                                                                             (fun h => q13) fun h => q15)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q3) fun h => q12) (Tropic.fork q9 6 (fun h => q11)
                                                                                                             fun h => q16))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5) fun h => q17) (Tropic.fork q9 10 (fun h => q6)
                                                                            fun h => q14)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => q18) fun h => q4) (Tropic.fork q9 14 (fun h => q19) (Tropic.fork q9 15 (fun h => q20) fun h =>
                                                                            q21)))) }
                                                                          have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 3 q15 27 rfl rfl) _ _ (Tropic.spot_intro q9 q22 0 q2 27 rfl rfl) _ _
                                                                            (Tropic.spot_intro q9 q22 4 q3 27 rfl rfl) (Tropic.Op.subRow q9 q3 q2)
                                                                          have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 5 q12 27 rfl rfl) _ _ (Tropic.spot_intro q9 q22 6 q11 27 rfl rfl) _ _
                                                                            (Tropic.spot_intro q9 q22 4 q3 27 rfl rfl) (Tropic.Op.subRow q9 q3 q11)
                                                                          have q25 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzNeg _ _ _ q24)
                                                                          have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ q2 _ (@Tropic.spot_intro q9 _ 0 q2 27 rfl rfl) t _
                                                                            (@Tropic.spot_intro q9 _ 1 t 27 rfl rfl) q13 _ (@Tropic.spot_intro q9 _ 2 q13 27 rfl rfl) (@Tropic.Op.subRow q9 q13 t))) _ q25
                                                                          have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 7 q16 27 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 t 27 rfl rfl) _ _
                                                                            (Tropic.spot_intro q9 q22 8 q5 27 rfl rfl) (Tropic.Op.subRow q9 q5 t)
                                                                          have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 11 q14 27 rfl rfl) _ _ (Tropic.spot_intro q9 q22 10 q6 27 rfl rfl) _ _
                                                                            (Tropic.spot_intro q9 q22 2 q13 27 rfl rfl) (Tropic.Op.subRow q9 q13 q6)
                                                                          have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q17 _ (@Tropic.spot_intro q9 q22 9 q17 27 rfl rfl) q6 _
                                                                            (@Tropic.spot_intro q9 q22 10 q6 27 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 8 q5 27 rfl rfl) (@Tropic.Op.subRow q9 q5 q6))) _ q28
                                                                          have q30 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
                                                                          have q31 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                                          have q32 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q22 6 q11 27 rfl rfl) q31
                                                                          have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q18 _ (@Tropic.spot_intro q9 q22 12 q18 27 rfl rfl) q4 _
                                                                            (@Tropic.spot_intro q9 q22 13 q4 27 rfl rfl) q3 _ (Tropic.spot_intro q9 q22 4 q3 27 rfl rfl) (@Tropic.Op.subRow q9 q3 q4))) _ (@Tropic.Lin.rzNeg q9 q22 _
                                                                            (@Tropic.Lin.radd q9 q22 q20 _ (Tropic.spot_intro q9 q22 15 q20 27 rfl rfl) q14 _ (Tropic.spot_intro q9 q22 11 q14 27 rfl rfl) q4 _
                                                                            (@Tropic.spot_intro q9 q22 13 q4 27 rfl rfl) (@Tropic.Op.subRow q9 q4 q14)))
                                                                          have q35 := Tropic.Lin.ofZero _ _ false q20 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q34)
                                                                          have q36 := Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q9 q22 6 q11 27 rfl rfl) rfl
                                                                          have q37 := Tropic.Lin.plus _ _ _ _ _ q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q36
                                                                          have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 14 q19 27 rfl rfl) _ _ (Tropic.spot_intro q9 q22 13 q4 27 rfl rfl) _ _
                                                                            (Tropic.spot_intro q9 q22 2 q13 27 rfl rfl) (Tropic.Op.subRow q9 q13 q4)
                                                                          have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q18 _ (Tropic.spot_intro q9 q22 12 q18 27 rfl rfl) q4 _
                                                                            (@Tropic.spot_intro q9 q22 13 q4 27 rfl rfl) q3 _ (Tropic.spot_intro q9 q22 4 q3 27 rfl rfl) (@Tropic.Op.subRow q9 q3 q4))) _ q41
                                                                          have q43 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q42)
                                                                          have q44 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                                          have q45 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q22 6 q11 27 rfl rfl) q44
                                                                          have q46 := Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q45
                                                                          have q49 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q9 q22 12 q18 27 rfl rfl) (Tropic.Op.minX q9 q3 q13)
                                                                          have q57 := fun (q55 : Tropic.Good q9 false false q13) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q55)
                                                                          have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ q27) _ (@Tropic.Lin.rzPlus q9 q22 _ (@Tropic.Lin.radd q9 q22 q17 _
                                                                            (@Tropic.spot_intro q9 q22 9 q17 27 rfl rfl) q6 _ (Tropic.spot_intro q9 q22 10 q6 27 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 8 q5 27 rfl rfl)
                                                                            (@Tropic.Op.subRow q9 q5 q6)) _ (@Tropic.Lin.rzNeg q9 q22 _ q28))
                                                                          have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q22 _ (@Tropic.Lin.radd q9 q22 q2 _ (Tropic.spot_intro q9 q22 0 q2 27 rfl rfl) t _
                                                                            (Tropic.spot_intro q9 q22 1 t 27 rfl rfl) q13 _ (Tropic.spot_intro q9 q22 2 q13 27 rfl rfl) (@Tropic.Op.subRow q9 q13 t)) _ (@Tropic.Lin.rzPlus q9 q22 _
                                                                            (@Tropic.Lin.rzNeg q9 q22 _ q23) _ q24)) _ q62
                                                                          have q64 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q9 q22 6 q11 27 rfl rfl) q44
                                                                          have q68 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q9 q22 7 q16 27 rfl rfl) (Tropic.Op.maxX q9 t q11)
                                                                          have q70 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q9 q22 11 q14 27 rfl rfl) (Tropic.Op.minY q9 q5 q13)
                                                                          have q95 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q18 _ (Tropic.spot_intro q9 q22 12 q18 27 rfl rfl) q4 _
                                                                            (Tropic.spot_intro q9 q22 13 q4 27 rfl rfl) q3 _ (Tropic.spot_intro q9 q22 4 q3 27 rfl rfl) (@Tropic.Op.subRow q9 q3 q4)))
                                                                          have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q2 _ (Tropic.spot_intro q9 q22 0 q2 27 rfl rfl) t _
                                                                            (Tropic.spot_intro q9 q22 1 t 27 rfl rfl) q13 _ (Tropic.spot_intro q9 q22 2 q13 27 rfl rfl) (@Tropic.Op.subRow q9 q13 t))) _ q95
                                                                          have q97 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q21 _ (@Tropic.spot_intro q9 q22 16 q21 27 rfl rfl) q11 _
                                                                            (Tropic.spot_intro q9 q22 6 q11 27 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 8 q5 27 rfl rfl) (@Tropic.Op.subRow q9 q5 q11)))
                                                                          have q98 := Tropic.Lin.rzPlus _ _ _ q96 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q97)
                                                                          have q99 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q9 q22 6 q11 27 rfl rfl) q31
                                                                          have q106 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q20 _ (Tropic.spot_intro q9 q22 15 q20 27 rfl rfl) q14 _
                                                                            (Tropic.spot_intro q9 q22 11 q14 27 rfl rfl) q4 _ (Tropic.spot_intro q9 q22 13 q4 27 rfl rfl) (@Tropic.Op.subRow q9 q4 q14)))
                                                                          have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q17 _ (Tropic.spot_intro q9 q22 9 q17 27 rfl rfl) q6 _
                                                                            (Tropic.spot_intro q9 q22 10 q6 27 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 8 q5 27 rfl rfl) (@Tropic.Op.subRow q9 q5 q6))) _ q106
                                                                          have q108 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q22 _ (@Tropic.Lin.rzNeg q9 q22 _ q41) _ (@Tropic.Lin.radd q9 q22 q21 _
                                                                            (@Tropic.spot_intro q9 q22 16 q21 27 rfl rfl) q11 _ (Tropic.spot_intro q9 q22 6 q11 27 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 8 q5 27 rfl rfl)
                                                                            (@Tropic.Op.subRow q9 q5 q11))) _ q107
                                                                          have q109 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q108) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q36
                                                                          have q111 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 0 q2 27 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 t 27 rfl rfl) _ _
                                                                            (Tropic.spot_intro q9 q22 2 q13 27 rfl rfl) (Tropic.Op.subRow q9 q13 t)
                                                                          have q112 := Tropic.Lin.rzPlus _ _ _ q111 _ (@Tropic.Lin.rzPlus q9 q22 _ (@Tropic.Lin.rzNeg q9 q22 _ q23) _ (@Tropic.Lin.radd q9 q22 q18 _
                                                                            (Tropic.spot_intro q9 q22 12 q18 27 rfl rfl) q4 _ (Tropic.spot_intro q9 q22 13 q4 27 rfl rfl) q3 _ (Tropic.spot_intro q9 q22 4 q3 27 rfl rfl)
                                                                            (@Tropic.Op.subRow q9 q3 q4)))
                                                                          have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ q41) _ (@Tropic.Lin.rzPlus q9 q22 _ (@Tropic.Lin.rzNeg q9 q22 _ q27) _ (@Tropic.Lin.radd q9 q22 q21 _
                                                                            (@Tropic.spot_intro q9 q22 16 q21 27 rfl rfl) q11 _ (Tropic.spot_intro q9 q22 6 q11 27 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 8 q5 27 rfl rfl)
                                                                            (@Tropic.Op.subRow q9 q5 q11)))
                                                                          have q114 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q112 _ q113)
                                                                          have q115 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q9 q22 6 q11 27 rfl rfl) q44
                                                                          have q116 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q9 q22 3 q15 27 rfl rfl) (Tropic.Op.maxX q9 q2 q11)
                                                                          have q117 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q115 (Tropic.Pack.spot (Nat.pow 27 3)) q116
                                                                          have q119 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q9 q22 14 q19 27 rfl rfl) (Tropic.Op.minY q9 q3 q13)
                                                                          have q135 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q9 q22 _ (@Tropic.Lin.radd q9 q22 q21 _ (Tropic.spot_intro q9 q22 16 q21 27 rfl rfl) q11 _
                                                                            (Tropic.spot_intro q9 q22 6 q11 27 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 8 q5 27 rfl rfl) (@Tropic.Op.subRow q9 q5 q11)) _ q29)
                                                                          have q136 := Tropic.Lin.plus _ _ _ _ _ q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q45
                                                                          have q138 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q9 q22 9 q17 27 rfl rfl) (Tropic.Op.minX q9 q5 q13)
                                                                          have q153 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q9 q22 16 q21 27 rfl rfl) (Tropic.Op.maxY q9 t q11)
                                                                          have q163 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q17 _ (Tropic.spot_intro q9 q22 9 q17 27 rfl rfl) q6 _
                                                                            (Tropic.spot_intro q9 q22 10 q6 27 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 8 q5 27 rfl rfl) (@Tropic.Op.subRow q9 q5 q6)))
                                                                          have q164 := Tropic.Lin.rzPlus _ _ _ q96 _ (Tropic.Lin.rzPlus _ _ _ q163 _ q106)
                                                                          have q181 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q9 q22 9 q17 27 rfl rfl) (Tropic.Op.minX q9 q5 q13)
                                                                          have q194 := fun (q1 : ¬q4 = 1 - q6) => have q84 := (fun (q82 : Tropic.Good q9 false false q20) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q9 q4 q14) q82) :);
                                                                            have q86 := (fun (q33 : ¬Tropic.Good q9 false false q15) => have q38 := (Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q9 q22 5 q12 27 rfl rfl)
                                                                            (Tropic.Op.maxComp q9 q2 q11 q33) :); have q47 := (Tropic.Step.of_zero _ q12 true (Tropic.Op.maxComp q9 q2 q11 q33) :);
                                                                            have q48 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q22 5 q12 27 rfl rfl) q47 :); have q54 := (fun (q40 : ¬Tropic.Cmp q9 q10 q13 q19) =>
                                                                            have q50 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 14 q19 27 rfl rfl) q40 :); have q51 := (Tropic.Lin.plus q9 q22 true q13
                                                                            (Tropic.Pack.spot (Nat.pow 27 12)) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 27 5))) q48 _ q51 :); (Tropic.Lin.finish q9 q22 true q13 true (Tropic.Pack.spot (Nat.pow 27 2))
                                                                            (Tropic.spot_intro q9 q22 2 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q52) 0 (@Tropic.checked q9 q22 _ 27 rfl rfl)
                                                                            (Tropic.Step.pos_one q9) :) :); have q59 := (fun (q39 : ¬Tropic.Good q9 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q57
                                                                            (Tropic.Op.minComp q9 q3 q13 q39) :); have q60 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q9 q22 12 q18 27 rfl rfl)
                                                                            (Classical.byContradiction q59) :); have q65 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q9 q22 5 q12 27 rfl rfl) q47 :);
                                                                            have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q65 :);
                                                                            have q67 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q63) _ q66 :); have q75 := (fun (q73 : Tropic.Good q9 true true q15) =>
                                                                            have q74 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxX q9 q2 q11) q73 :); (q33 q74 :) :); have q77 := (fun (q61 : ¬Tropic.Cmp q9 q10 q15 q17) =>
                                                                            have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 9 q17 27 rfl rfl) q61 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 27 9))) q69 (Tropic.Pack.spot (Nat.pow 27 11)) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                            (Nat.pow 27 7)) q68 _ q71 :); (Tropic.Lin.finish q9 q22 true q15 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q9 q22 3 q15 27 rfl rfl)
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
                                                                            (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.spot (Nat.pow 27 11)))))
                                                                            (Tropic.Lin.plus _ _ _ _ _ q67 _ q72) 0 (@Tropic.checked q9 q22 _ 27 rfl rfl) q75 :) :); have q78 := (Tropic.Step.cmp_link _ _ _ _
                                                                            (Classical.byContradiction q77) q33 :); have q79 := (Tropic.Lin.ofGood _ _ false q20 false _ _ (Tropic.spot_intro q9 q22 11 q14 27 rfl rfl)
                                                                            (Tropic.Op.minComp q9 q5 q13 q78) :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q60 (Tropic.Pack.spot (Nat.pow 27 11)) q79 :);
                                                                            have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q38 _ q80 :); (Tropic.Lin.finish q9 q22 false q20 true (Tropic.Pack.spot
                                                                            (Nat.pow 27 15)) (Tropic.spot_intro q9 q22 15 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 13))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q81) 0 (@Tropic.checked q9 q22 _ 27 rfl rfl) q84 :) :);
                                                                            have q87 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q86) :); have q88 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                                                                            (Tropic.spot_intro q9 q22 3 q15 27 rfl rfl) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 6)) q32 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 3))) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q30) _ q89 :); have q100 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
                                                                            (Tropic.spot_intro q9 q22 3 q15 27 rfl rfl) q87 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 6)) q99 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 3))) q100 :); have q102 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q98) _ q101 :); have q150 := (fun
                                                                            (q105 : ¬Tropic.Good q9 false false q16) => have q120 := (Tropic.Step.of_zero _ q21 true (Tropic.Op.maxComp q9 t q11 q105) :);
                                                                            have q121 := (Tropic.Lin.ofGood q9 q22 true q16 true q21 (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.spot_intro q9 q22 16 q21 27 rfl rfl) q120 :);
                                                                            have q122 := (Tropic.Lin.plus q9 q22 true q16 (Tropic.Pack.spot (Nat.pow 27 14)) q119 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) q121 :);
                                                                            have q127 := (fun (q125 : Tropic.Good q9 true true q16) => have q126 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxX q9 t q11) q125 :); (q105 q126 :) :);
                                                                            have q129 := (fun (q110 : ¬Tropic.Cmp q9 q10 q16 q18) => have q118 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 12 q18 27 rfl rfl) q110 :);
                                                                            have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q118 _ q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ _
                                                                            (Tropic.Lin.plus _ _ _ _ _ q114 _ q117) _ q123 :); (Tropic.Lin.finish q9 q22 true q16 true (Tropic.Pack.spot (Nat.pow 27 7))
                                                                            (Tropic.spot_intro q9 q22 7 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot
                                                                            (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot
                                                                            (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.spot
                                                                            (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 27 16)))))) q124 0 (@Tropic.checked q9 q22 _ 27 rfl rfl) q127 :) :); have q130 := (Tropic.Step.cmp_link _ _ _ _
                                                                            (Classical.byContradiction q129) q105 :); have q131 := (Tropic.Lin.ofGood _ _ false q20 false _ _ (Tropic.spot_intro q9 q22 14 q19 27 rfl rfl)
                                                                            (Tropic.Op.minComp q9 q3 q13 q130) :); have q132 := (Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q9 q22 16 q21 27 rfl rfl)
                                                                            (Tropic.Op.maxComp q9 t q11 q105) :); have q137 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q22 16 q21 27 rfl rfl) q120 :); have q143 := (fun
                                                                            (q134 : ¬Tropic.Cmp q9 q10 q13 q14) => have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 11 q14 27 rfl rfl) q134 :);
                                                                            have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q138 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q139 :);
                                                                            have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) q137 _ q140 :); (Tropic.Lin.finish q9 q22 true q13 true
                                                                            (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q9 q22 2 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q136 _ q141) 0
                                                                            (@Tropic.checked q9 q22 _ 27 rfl rfl) (Tropic.Step.pos_one q9) :) :); have q145 := (fun (q133 : ¬Tropic.Good q9 false false q17) => Tropic.Step.cmp_link _ _ _ _
                                                                            (Classical.byContradiction q143) q57 (Tropic.Op.minComp q9 q5 q13 q133) :); have q146 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _
                                                                            (Tropic.spot_intro q9 q22 9 q17 27 rfl rfl) (Classical.byContradiction q145) :); have q147 := (Tropic.Lin.plus q9 q22 false q20 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 16))) q132 (Tropic.Pack.spot (Nat.pow 27 9)) q146 :); have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 14)) q131 _ q147 :);
                                                                            (Tropic.Lin.finish q9 q22 false q20 true (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro q9 q22 15 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 13)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 6)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
                                                                            (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16)))
                                                                            (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Lin.plus _ _ _ _ _ q109 _ q148) 0 (@Tropic.checked q9 q22 _ 27 rfl rfl) q84 :) :);
                                                                            have q151 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q150) :); have q152 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
                                                                            (Tropic.spot_intro q9 q22 7 q16 27 rfl rfl) q151 :); have q154 := (Tropic.Lin.plus q9 q22 true q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q152
                                                                            (Tropic.Pack.spot (Nat.pow 27 16)) q153 :); have q160 := (fun (q94 : ¬Tropic.Good q9 false false q18) => have q103 := (Tropic.Step.of_zero _ q19 true
                                                                            (Tropic.Op.minComp q9 q3 q13 q94) :); have q104 := (Tropic.Lin.ofGood q9 q22 true q18 true q19 (Tropic.Pack.spot (Nat.pow 27 14))
                                                                            (Tropic.spot_intro q9 q22 14 q19 27 rfl rfl) q103 :); have q155 := (Tropic.Lin.plus q9 q22 true q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) q104
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.spot (Nat.pow 27 16))) q154 :); have q158 := (fun
                                                                            (q156 : Tropic.Good q9 true true q18) => have q157 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.minX q9 q3 q13) q156 :); (q94 q157 :) :);
                                                                            (Tropic.Lin.finish q9 q22 true q18 true (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.spot_intro q9 q22 12 q18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
                                                                            (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12))
                                                                            (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q155) 0
                                                                            (@Tropic.checked q9 q22 _ 27 rfl rfl) q158 :) :); have q161 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q9 q22 12 q18 27 rfl rfl)
                                                                            (Classical.byContradiction q160) :); have q165 := (Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q9 q22 3 q15 27 rfl rfl)
                                                                            (Classical.byContradiction q86) :); have q166 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q164) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 3))) q165 :); have q167 := (Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q9 q22 7 q16 27 rfl rfl) (Classical.byContradiction q150) :);
                                                                            have q172 := (fun (q162 : Tropic.Good q9 false false q17) => have q168 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q9 q22 9 q17 27 rfl rfl) q162 :);
                                                                            have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q167 (Tropic.Pack.spot (Nat.pow 27 9)) q168 :);
                                                                            have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q161 _ q169 :); (Tropic.Lin.finish q9 q22 false q20 true (Tropic.Pack.spot (Nat.pow 27 15))
                                                                            (Tropic.spot_intro q9 q22 15 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot
                                                                            (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                                                            (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.spot
                                                                            (Nat.pow 27 9))))) (Tropic.Lin.plus _ _ _ _ _ q166 _ q170) 0 (@Tropic.checked q9 q22 _ 27 rfl rfl) q84 :) :);
                                                                            have q173 := (Tropic.Lin.ofGood _ _ false q20 false _ _ (Tropic.spot_intro q9 q22 11 q14 27 rfl rfl) (Tropic.Op.minComp q9 q5 q13 q172) :);
                                                                            have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q161 (Tropic.Pack.spot (Nat.pow 27 11)) q173 :); have q177 := (fun
                                                                            (q92 : Tropic.Good q9 false false q12) => have q93 := (Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q9 q22 5 q12 27 rfl rfl) q92 :);
                                                                            have q175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q93 _ q174 :); (Tropic.Lin.finish q9 q22 false q20 true (Tropic.Pack.spot
                                                                            (Nat.pow 27 15)) (Tropic.spot_intro q9 q22 15 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 13))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q175) 0 (@Tropic.checked q9 q22 _ 27 rfl rfl) q84 :) :);
                                                                            have q179 := (fun (q91 : Tropic.Cmp q9 q10 q12 q16) => Tropic.Step.cmp_link _ _ _ _ q91 q177 (Classical.byContradiction q150) :);
                                                                            have q180 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 7 q16 27 rfl rfl) q179 :); have q190 := (fun (q185 : Tropic.Good q9 true true q12) =>
                                                                            have q186 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q9 q2 q11) q185 :); have q187 := (Tropic.Lin.ofGood _ _ false q20 true _ _
                                                                            (Tropic.spot_intro q9 q22 5 q12 27 rfl rfl) q186 :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q187 _ q174 :);
                                                                            (Tropic.Lin.finish q9 q22 false q20 true (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro q9 q22 15 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 13)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot
                                                                            (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11)))))
                                                                            (Tropic.Lin.plus _ _ _ _ _ q37 _ q188) 0 (@Tropic.checked q9 q22 _ 27 rfl rfl) q84 :) :); have q192 := (fun (q7 : ¬Tropic.Cmp q9 q10 q12 q14) =>
                                                                            have q182 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 11 q14 27 rfl rfl) q7 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                            (Nat.pow 27 9)) q181 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q182 :); have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 7))) q180 _ q183 :); (Tropic.Lin.finish q9 q22 true q12 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro q9 _ 5 q12 27 rfl rfl)
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                                                            (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 2))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))))
                                                                            (Tropic.Lin.plus _ _ _ _ _ q90 _ q184) 0 (@Tropic.checked q9 q22 _ 27 rfl rfl) q190 :) :);
                                                                            (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q192) q177 (Tropic.Op.minComp q9 q5 q13 q172) :)
                                                                          exact Classical.byContradiction q194)]; ring

theorem sup_scale : (X ⊔ Y).scale a ma = (X.scale a ma) ⊔ (Y.scale a ma) := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [((x.sup y).scale a ma).eq_iff ((x.scale a ma).sup (y.scale a ma))]
  intro i _; simp; (set_option backward.isDefEq.respectTransparency false in
                    let q2 := max a 0
                    let q3 := x.val i
                    let q4 := y.val i
                    let q5 := max q3 q4
                    let q6 := q2 * q5
                    let q7 := q2 * q3
                    let q8 := q2 * q4
                    let q9 := max q7 q8
                    have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q12 : (Cash.Proof.Setup (NSA.Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q11 }
                    have q13 := @Cash.Proof.normAtom (NSA.Obj.El (fixed ℝ)) q12 q9
                    have q14 := @Cash.Proof.normAtom (NSA.Obj.El (fixed ℝ)) q12 q2
                    have q15 := @Cash.Proof.normAtom (NSA.Obj.El (fixed ℝ)) q12 q5
                    let q16 := Cash.Proof.pre q5 1 Cash.Proof.eps
                    have q17 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) q12 q16)
                    have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 (@Eq.refl Bool true)
                    let q19 := Cash.Proof.pre q2 1 q16
                    have q20 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) q12 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q21 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q14 q15 q18) q20
                    have q22 := Cash.Proof.normSub _ _ _ _ _ q13 q21 (@Cash.Proof.aj _ _ _ _)
                    have q23 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q9) => Cash.Proof.certify _ _ _ _ q22 q10
                    let q25 := Cash.Proof.pre q9 1 Cash.Proof.eps
                    have q26 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) q12 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                    have q28 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q27
                    have q29 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q14 q15 q18) (Cash.Proof.normNeg _ _ _ q13 q26) q28
                    have q30 := fun (q24 : Cash.Proof.cmp Cash.Proof.Kind.gt q9 q6) => Cash.Proof.certify _ _ _ _ q29 q24
                    let q33 := max q7 q8
                    have q34 := @Cash.Proof.normAtom (NSA.Obj.El (fixed ℝ)) q12 q3
                    let q35 := Cash.Proof.pre q3 1 Cash.Proof.eps
                    have q36 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) q12 q35)
                    have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                    have q38 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q14 q34 q37) (Cash.Proof.normNeg _ _ _ q13 q26) (@Cash.Proof.ajs _ _ _ q27)
                    have q40 := fun (q32 : q33 = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q32
                    have q42 := @Cash.Proof.normAtom (NSA.Obj.El (fixed ℝ)) q12 q4
                    have q43 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.pre q4 1 Cash.Proof.eps)
                    have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q43) rfl
                    have q45 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q14 q42 q44) (Cash.Proof.normNeg _ _ _ q13 q26) (@Cash.Proof.ajs _ _ _ q27)
                    have q47 := fun (q41 : q33 = q8) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q45 q41
                    have q48 := @Cash.Rules.max_rule (NSA.Obj.El (fixed ℝ)) q12 q7 q8
                    have q50 := @Cash.Rules.max_rule (NSA.Obj.El (fixed ℝ)) q12 a 0
                    have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ q14 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (And.left
                      (And.right q50))
                    have q52 := @Cash.Rules.max_rule (NSA.Obj.El (fixed ℝ)) q12 q3 q4
                    have q53 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) q12 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q54 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q34 q53) (@Cash.Proof.aj _ _ _ _)
                    have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 (And.left q52)
                    have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q36 rfl
                    have q57 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q35))
                    have q58 := Cash.Proof.hmul _ _ _ _ _ q51 q55 (Cash.Proof.mulR _ _ _ _ _ _ q18 q56 q57)
                    have q63 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q64 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q42 q63) (@Cash.Proof.ajs _ _ _ _)
                    have q65 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q64 (And.left (And.right q52))
                    have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q43) rfl
                    have q67 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
                    have q68 := Cash.Proof.hmul _ _ _ _ _ q51 q65 (Cash.Proof.mulR _ _ _ _ _ _ q66 q18 q67)
                    have q71 := fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19))) => have q59 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q31 q58
                      (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.cLeaf _ _ q19 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _)) :); have q61 := (fun (q49 : Cash.Proof.Holds Cash.Proof.Kind.eq
                      (Cash.Proof.node q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q35)))) => have q60 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q59 (@Cash.Proof.both _ _ q27 _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q25 _ _
                      (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q60 :) :); have q62 := (Or.resolve_left (Or.imp q40 q47 (And.right (And.right q48))) q61 :);
                      have q69 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q68 q31 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ q20 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
                      have q70 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q62 q69 (@Cash.Proof.both _ _ q27 _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true))
                      (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q70 :)
                    let q74 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
                    have q75 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) q12 q16)
                    have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                    have q77 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) q12 q35)
                    have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q77 rfl
                    have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) q12 q19) rfl
                    have q81 := @Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.pre q2 1 q35)
                    have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
                    have q83 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q35)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
                    have q85 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.pre q2 1 q35) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q86 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q14 q34 q37) q85
                    have q87 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q35))
                    have q88 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q86 q87) (And.left q48)
                    have q94 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) q12 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q95 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                    have q96 := Cash.Proof.normSub _ _ _ _ _ q34 (Cash.Proof.normNeg _ _ _ q15 q94) q95
                    have q98 := fun (q93 : max q3 q4 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q96 q93
                    have q101 := fun (q99 : max q3 q4 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q4 q5 _ _ _ q42 (Cash.Proof.normNeg _ _ _ q15 q94) (@Cash.Proof.aj _ _ _ _)) q99
                    have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q75 rfl
                    have q107 := @Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.pre q4 1 Cash.Proof.eps)
                    have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q107) rfl
                    have q109 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
                    have q111 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q112 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q14 q42 q44) q111
                    have q113 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)))
                    have q114 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q112 q113) (And.left (And.right q48))
                    have q118 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) q12 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q119 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) q12 Cash.Proof.z
                    have q120 := Cash.Proof.branchWeak _ _ (Cash.Proof.both _ _ _ _ _ _ _ q118 q53 q119)
                    have q121 := fun (q72 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19))) => have q89 := (Cash.Proof.hadd _ _ _ _ _ q72 q88 (@Cash.Proof.left0 _ _ q27 _ _ _ _
                      (@Cash.Proof.right0 _ _ _ _ q27 _ _ (@Cash.Proof.cLeaf _ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q91 := (fun (q73 : Cash.Proof.Holds Cash.Proof.Kind.ge q74) =>
                      have q79 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heq _ _ _ q74 q55 q73 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q35 _ _ (@Eq.refl Bool true))
                      (@Cash.Proof.azl _ _ _))) (Cash.Proof.mulL _ _ _ _ _ _ q76 q78 q57) :); have q84 := (Cash.Proof.heqMul _ _ _ q79 (Cash.Proof.mulL _ _ _ _ _ _ q82 q80 q83) :);
                      have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q84 q89 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q85 (@Cash.Proof.cLeaf _ _ q19 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q90 :) :);
                      have q115 := (Cash.Proof.hadd _ _ _ _ _ q72 q114 (@Cash.Proof.both _ _ q27 _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.azl _ _ _)) :); have q117 := (fun
                      (q92 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35))) => have q104 := (fun (q102 : Cash.Proof.Holds Cash.Proof.Kind.eq q74) => Cash.Proof.hfalse
                      (@Cash.Proof.hadd _ _ _ _ q74 _ _ q102 q92 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q16 _ _ (@Eq.refl Bool true)) q53 (@Cash.Proof.azl _ _ _))) :); have q105 := (Or.resolve_left (Or.imp q98 q101
                      (And.right (And.right q52))) q104 :); have q110 := (Cash.Proof.heqMul _ _ _ q105 (Cash.Proof.mulL _ _ _ _ _ _ q108 q106 q109) :); have q116 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q110 q115
                      (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q111 (@Cash.Proof.cLeaf _ _ q19 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q116 :) :); (Or.elim q120 q91 q117 :)
                    have q123 := fun (q1 : ¬q6 = q9) => Or.elim (Or.imp q23 q30 (Cash.Proof.neCases _ _ _ q1)) q71 q121
                    exact Classical.byContradiction q123)

theorem sup_shift : (X ⊔ Y).shift a ma = X.shift a ma ⊔ Y.shift a ma := by ext1; simp
theorem inf_shift : (X ⊓ Y).shift a ma = X.shift a ma ⊓ Y.shift a ma := by ext1; simp

@[simp] theorem over_scale : (X.scale a ma).over (Y.scale a ma) =
    max (G.res a) 0 * X.over Y := by rw [over_eq, ← sup_scale, tr_scale,tr_scale,over_eq,mul_sub]

@[simp] theorem over_shift : (X.shift a ma).over (Y.shift a ma) = X.over Y := by
  rw [over_eq,← sup_shift,tr_shift,tr_shift,over_eq]; ring

@[simp] theorem d₁_scale : (X.scale a ma).d₁ (Y.scale a ma) =
    max (G.res a) 0 * X.d₁ Y := by simp [d₁,mul_add]

@[simp] theorem d₁_shift : (X.shift a ma).d₁ (Y.shift a ma) = X.d₁ Y := by simp [d₁]

@[simp] theorem over_const : (V.const a ma).over (V.const b mb) =
    max (G.res a - G.res b) 0 * V.dim := by
  obtain ⟨F,_,_⟩ := (0 : V.Flag).ordered_frame
  rw [(F.const a ma).over (F.const b mb), ← F.sum_mass]
  (suffices q0 : ∀ (i : NSA.Obj.El F.index), max (Frame.Code.res (Frame.const F a ma) i - Frame.Code.res (Frame.const F b mb) i) 0 * Frame.mass F i = max (Scale.res G a - Scale.res G b) 0 * Frame.mass F i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := F.index
      have q11 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@Frame.Code.legal_res G κ C V F (const V a ma) (Frame.const F a ma) q1 :); have q6 := (Plot.app (@Scale.legal_sub G q1)
        (Plot.app q5 q4) :); have q7 := (@Frame.Code.legal_res G κ C V F (const V b mb) (Frame.const F b mb) q1 :); have q8 := (Plot.app (@Scale.legal_max G q1) (Plot.app q6 (Plot.app q7 q4)) :); have q9 := (Plot.app q8 (@legal_auto _ _ _
        (Scale.instAllLegalR G) 0 q1) :); (Plot.app (Plot.app (@Scale.legal_mul G q1) q9) (Plot.app (@Frame.legal_mass G κ C V F q1) q4) :)
      have q12 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => max (Frame.Code.res
        (Frame.const F a ma) i - Frame.Code.res (Frame.const F b mb) i) 0 * Frame.mass F i) q11
      have q13 := @Frame.small G κ C V F
      have q14 := @Scale.small_hFinite _ _ q13
      let q15 := @HFinset.univ q3 q14
      have q16 := @testable_sub _ (HFinset.pred q15) (@Scale.Small.testable _ _ q13)
      have q17 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q16
      have q18 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q13)
      have q19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q15)) (fun i => max (Frame.Code.res (Frame.const F a ma) i - Frame.Code.res
        (Frame.const F b mb) i) 0 * Frame.mass F i) q12
      have q23 := fun (q20 : Probe) (q21 : NSA.Obj.El q20.obj → NSA.Obj.El q3) (q22 : Plot q21) => Plot.app (@Frame.legal_mass G κ C V F q20) q22
      have q24 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Frame.mass F i) q23
      have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q15)) (fun i => Frame.mass F i) q24
      have q26 := Sums.mul_left _ (max (Scale.res G a - Scale.res G b) 0) q25
      have q27 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q17 q18 _ (@instSupportCount q3 q15)
      have q28 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q19 q26 True.intro q0)); intro; simp

@[simp] theorem d₁_const : (V.const a ma).d₁ (V.const b mb) =
    |G.res a - G.res b| * V.dim := by
  rw [d₁,over_const,over_const,← add_mul]; congr 1; (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := Scale.res G a - Scale.res G b
                                                     let q3 := max q2 0
                                                     let q4 := Scale.res G b - Scale.res G a
                                                     let q5 := max q4 0
                                                     let q6 := q3 + q5
                                                     let q7 := |q2|
                                                     have q8 := @Scale.instIsStrictOrderedRingR G
                                                     let q9 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q8 }
                                                     let q10 := Tropic.Op.sub q9 q3 q2
                                                     let q11 := Tropic.Step.zero q9
                                                     let q12 := Tropic.Op.sub q9 q3 q11
                                                     let q13 := Tropic.Op.sub q9 q5 q4
                                                     let q14 := Tropic.Op.sub q9 q5 q11
                                                     let q15 := Tropic.Op.neg q9 q2
                                                     let q16 := Tropic.Op.sub q9 q7 q2
                                                     let q17 := Tropic.Op.sub q9 q6 q7
                                                     let q18 : (Tropic.Basis q9) := { base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q2) fun h => Scale.res G b) (Tropic.fork q9 2
                                                                                        (fun h => Scale.res G a) fun h => q10)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q3) fun h => q12) (Tropic.fork q9 6 (fun h => q11) fun h => q4)))
                                                                                        (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q13) fun h => q5) (Tropic.fork q9 10 (fun h => q14) fun h => q15)) (Tropic.fork q9 13
                                                       (Tropic.fork q9 12 (fun h => q16) fun h => q7) (Tropic.fork q9 14 (fun h => Tropic.Op.sub q9 q7 q15) (Tropic.fork q9 15 (fun h => q6) fun h => q17)))) }
                                                     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q3 29 rfl rfl)
                                                       (Tropic.Op.subRow q9 q3 q2)
                                                     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q3 29 rfl rfl)
                                                       (Tropic.Op.subRow q9 q3 q11)
                                                     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
                                                     have q22 := Tropic.spot_intro q9 q18 1 (Scale.res G b) 29 rfl rfl
                                                     have q23 := Tropic.spot_intro q9 q18 2 (Scale.res G a) 29 rfl rfl
                                                     have q24 := Tropic.Op.subRow q9 (Scale.res G a) (Scale.res G b)
                                                     have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) _ _ q22 _ _ q23 q24
                                                     have q26 := Tropic.Op.subRow q9 (Scale.res G b) (Scale.res G a)
                                                     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 7 q4 29 rfl rfl) _ _ q23 _ _ q22 q26
                                                     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl)
                                                       (Tropic.Op.subRow q9 q5 q11)
                                                     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q13 _ (@Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q4 _
                                                       (Tropic.spot_intro q9 q18 7 q4 29 rfl rfl) q5 _ (@Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) (@Tropic.Op.subRow q9 q5 q4))) _ q28
                                                     have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q21) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
                                                     have q31 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q11)
                                                     have q32 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) q31
                                                     have q33 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q32 2
                                                     have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q30) _ q33
                                                     have q35 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) (Tropic.Op.maxX q9 q2 q11)
                                                     have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q16 _ (@Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) q2 _
                                                       (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) q7 _ (@Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (@Tropic.Op.subRow q9 q7 q2))) _ (@Tropic.Lin.radd q9 q18 _ _
                                                       (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) q15 _ (@Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q7 _ (@Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (@Tropic.Op.subRow q9 q7 q15))
                                                     have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q15 _ (@Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q2 _
                                                       (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) q11 _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) (@Tropic.Op.negRow q9 q2))) _ q37
                                                     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzTimes q9 q18 _ q19 2) _ (@Tropic.Lin.rzTimes q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q20) 2)) _ q38
                                                     have q40 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q11)
                                                     have q41 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) q40
                                                     have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q39) (Tropic.Pack.spot (Nat.pow 29 6)) q41
                                                     have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q25) _ q20) _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q27) _
                                                       (@Tropic.Lin.radd q9 q18 q13 _ (@Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q4 _ (Tropic.spot_intro q9 q18 7 q4 29 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl)
                                                       (@Tropic.Op.subRow q9 q5 q4)))
                                                     have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) q15 _
                                                       (@Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q7 _ (@Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (@Tropic.Op.subRow q9 q7 q15))) _ (@Tropic.Lin.rzNeg q9 q18 _
                                                       (@Tropic.Lin.radd q9 q18 q17 _ (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) q7 _ (@Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) q6 _ (@Tropic.spot_intro q9 q18 15 q6 29 rfl rfl)
                                                       (@Tropic.Op.subRow q9 q6 q7)))
                                                     have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.radd q9 q18 q3 _ (Tropic.spot_intro q9 q18 4 q3 29 rfl rfl) q5 _
                                                       (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) q6 _ (@Tropic.spot_intro q9 q18 15 q6 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q18 q15 _ (@Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q2 _
                                                       (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) q11 _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) (@Tropic.Op.negRow q9 q2))) _ q45
                                                     have q47 := Tropic.Lin.ofZero _ _ false q17 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q46)
                                                     let q52 := Tropic.Step.two q9
                                                     have q55 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) (Tropic.Op.maxX q9 q4 q11)
                                                     have q59 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) q31
                                                     have q60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q59 2
                                                     have q61 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q10 _ q30) _ q60
                                                     have q71 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl)
                                                       (Tropic.Op.negRow q9 q2)
                                                     have q72 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 13 q7 29 rfl rfl)
                                                       (Tropic.Op.subRow q9 q7 q2)
                                                     have q73 := Tropic.Lin.rzPlus _ _ _ q72 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) q15 _
                                                       (Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q7 _ (Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (@Tropic.Op.subRow q9 q7 q15)))
                                                     have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzTimes q9 q18 _ (Tropic.Lin.rzNeg _ _ _ q19) 2) _ (@Tropic.Lin.rzTimes q9 q18 _ q20 2)) _
                                                       (Tropic.Lin.rzPlus _ _ _ q71 _ q73)
                                                     have q75 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q74) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q59
                                                     have q78 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) (Tropic.Op.maxY q9 q2 q15)
                                                     have q94 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) (Tropic.Op.maxX q9 q2 q15)
                                                     have q96 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 4 q3 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 15 q6 29 rfl rfl) rfl
                                                     have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ q72) _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q17 _ (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) q7 _
                                                       (Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) q6 _ (Tropic.spot_intro q9 q18 15 q6 29 rfl rfl) (@Tropic.Op.subRow q9 q6 q7)))
                                                     have q98 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ q19 _ q28) _ (Tropic.Lin.rzPlus _ _ _ q96 _ q97)
                                                     have q99 := Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) rfl
                                                     have q100 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q17 _ q98) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q99
                                                     have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ q27) _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.radd q9 q18 q13 _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q4 _
                                                       (Tropic.spot_intro q9 q18 7 q4 29 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) (@Tropic.Op.subRow q9 q5 q4)) _ (@Tropic.Lin.rzNeg q9 q18 _ q28))
                                                     have q108 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q25) _ (@Tropic.Lin.rzPlus q9 q18 _ q19 _ (@Tropic.Lin.rzNeg q9 q18 _ q20))) _ q107
                                                     have q109 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 6)) q41 2
                                                     have q110 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q108) _ q109
                                                     have q112 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) (Tropic.Op.maxY q9 q4 q11)
                                                     have q140 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Tropic.Op.maxY q9 q2 q11)
                                                     have q147 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) q40
                                                     have q148 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 6)) q147 2
                                                     have q149 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q14 _ q108) _ q148
                                                     have q180 := fun (q1 : ¬q6 = q7) => have q88 := (fun (q86 : Tropic.Good q9 false false q17) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q9 q6 q7) q86) :); have q90 := (fun
                                                       (q43 : ¬Tropic.Good q9 false false q10) => have q48 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Tropic.Op.maxComp q9 q2 q11 q43) :);
                                                       have q49 := (Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q48 :); have q53 := (Tropic.Step.of_zero _ q12 true (Tropic.Op.maxComp q9 q2 q11 q43) :);
                                                       have q54 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) q53 :); have q64 := (fun (q62 : Tropic.Good q9 true true q10) =>
                                                       have q63 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxX q9 q2 q11) q62 :); (q43 q63 :) :); have q66 := (fun (q51 : ¬Tropic.Cmp q9 q52 q10 q14) =>
                                                       have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) q51 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q55
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q54 _ q57 :);
                                                       (Tropic.Lin.finish q9 q18 true q10 true (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))))
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))))
                                                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q58) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q64 :) :); have q68 := (fun
                                                       (q50 : ¬Tropic.Good q9 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q43 (Tropic.Op.maxComp q9 q4 q11 q50) :);
                                                       have q69 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) (Classical.byContradiction q68) :); have q76 := (Tropic.Lin.times _ _ _ _
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q54 2 :); have q82 := (fun (q70 : ¬Tropic.Cmp q9 q52 q10 q16) => have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                       (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) q70 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q77 (Tropic.Pack.spot
                                                       (Nat.pow 29 14)) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ q75 _ (Tropic.Lin.plus _ _ _ _ _ q76 _ q79) :); (Tropic.Lin.finish q9 q18 true q10 true (Tropic.Pack.spot (Nat.pow 29 3))
                                                       (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))
                                                       (Tropic.Pack.spot (Nat.pow 29 14))))) q80 1 (@Tropic.checked q9 q18 _ 29 rfl rfl) q64 :) :); have q83 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q43 :);
                                                       have q84 := (Tropic.Lin.ofGood _ _ false q17 false _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) (Tropic.Op.maxComp q9 q2 q15 q83) :); have q85 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q69 (Tropic.Pack.spot (Nat.pow 29 14)) q84 :); (Tropic.Lin.finish q9 q18 false q17 true (Tropic.Pack.spot (Nat.pow 29 16))
                                                       (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.spot (Nat.pow 29 14)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q85) 0
                                                       (@Tropic.checked q9 q18 _ 29 rfl rfl) q88 :) :); have q91 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q90) :); have q92 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                                                       (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) q91 :); have q93 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q92 2 :); have q103 := (fun
                                                       (q101 : Tropic.Cmp q9 q52 q17 q10) => Tropic.Step.cmp_link _ _ _ _ q101 q88 (Classical.byContradiction q90) :); have q104 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                       (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) q103 :); have q135 := (fun (q36 : ¬Tropic.Good q9 false false q12) => have q117 := (fun (q115 : Tropic.Good q9 true true q12) =>
                                                       have q116 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q9 q2 q11) q115 :); (q36 q116 :) :); have q119 := (fun (q106 : ¬Tropic.Cmp q9 q52 q12 q13) =>
                                                       have q111 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q106 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 8))) q111 (Tropic.Pack.spot (Nat.pow 29 10)) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q92 _ q113 :);
                                                       (Tropic.Lin.finish q9 q18 true q12 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 29 9)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 6)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Lin.plus _ _ _ _ _ q110 _ q114) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q117 :) :);
                                                       have q120 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q36 :); have q122 := (fun (q105 : Tropic.Cmp q9 q52 q17 q14) => Tropic.Step.cmp_link _ _ _ _ q105 q88
                                                       (Tropic.Op.maxComp q9 q4 q11 q120) :); have q123 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) q122 :); have q128 := (fun
                                                       (q95 : ¬Tropic.Cmp q9 q52 q17 q16) => have q124 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) q95 :); have q125 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q123 (Tropic.Pack.spot (Nat.pow 29 12)) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 3))) q104 _ q125 :); (Tropic.Lin.finish q9 q18 false q17 true (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 29 15)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q126) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q88 :) :);
                                                       have q129 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) q88 :); have q130 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9 q7 q15) true
                                                       (Tropic.Op.maxComp q9 q2 q15 q129) :); have q131 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) q130 :); have q132 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.spot (Nat.pow 29 12)) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ _ q42 _
                                                       (Tropic.Lin.plus _ _ _ _ _ q93 _ q132) :); (Tropic.Lin.finish q9 q18 true q12 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot
                                                       (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11))
                                                       (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14))
                                                       (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))))) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 29 3))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))))) q133 1
                                                       (@Tropic.checked q9 q18 _ 29 rfl rfl) q117 :) :); have q136 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q135) :); have q137 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
                                                       (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) q136 :); have q139 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) q91 :); have q154 := (fun
                                                       (q138 : ¬Tropic.Good q9 false false q14) => have q142 := (fun (q141 : ¬Tropic.Good q9 false false q13) => q138 (Tropic.Op.maxComp q9 q4 q11 q141) :);
                                                       have q143 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q142) :); have q144 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q143 :);
                                                       have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 5)) q140 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q144 :); have q146 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q139 _ q145 :); have q152 := (fun (q150 : Tropic.Good q9 true true q14) => have q151 := (Tropic.Step.sign_zero _ q14
                                                       (Tropic.Op.maxY q9 q4 q11) q150 :); (q138 q151 :) :); (Tropic.Lin.finish q9 q18 true q14 true (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot
                                                       (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot
                                                       (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot
                                                       (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7))
                                                       (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
                                                       (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10))
                                                       (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 6)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q146) 0
                                                       (@Tropic.checked q9 q18 _ 29 rfl rfl) q152 :) :); have q155 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q154) :); have q156 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
                                                       (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) q155 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q137 (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 10))) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 3)) q35 _ q157 :); have q165 := (fun (q163 : Tropic.Cmp q9 q52 q17 q14) =>
                                                       Tropic.Step.cmp_link _ _ _ _ q163 q88 (Classical.byContradiction q154) :); have q166 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) q165 :);
                                                       have q171 := (fun (q162 : ¬Tropic.Cmp q9 q52 q17 q16) => have q167 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) q162 :);
                                                       have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q166 (Tropic.Pack.spot (Nat.pow 29 12)) q167 :); have q169 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q104 _ q168 :); (Tropic.Lin.finish q9 q18 false q17 true (Tropic.Pack.spot (Nat.pow 29 16))
                                                       (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10))
                                                       (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4))
                                                       (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.spot (Nat.pow 29 12)))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q100 _ q169) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q88 :) :); have q172 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q171) q88 :);
                                                       have q173 := (Tropic.Lin.ofGood _ _ false q17 false _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) (Tropic.Op.maxComp q9 q2 q15 q172) :);
                                                       have q175 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Classical.byContradiction q135) :); have q176 := (Tropic.Lin.plus _ _ _ _ _ q47
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q175 :); have q178 := (fun (q159 : Tropic.Good q9 true true q13) => have q160 := (Tropic.Step.sign_zero _ q13
                                                       (Tropic.Op.maxX q9 q4 q11) q159 :); have q161 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q160 :); have q174 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q161 (Tropic.Pack.spot (Nat.pow 29 14)) q173 :); (Tropic.Lin.finish q9 q18 false q17 true (Tropic.Pack.spot (Nat.pow 29 16))
                                                       (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.spot (Nat.pow 29 14)))) (Tropic.Lin.plus _ _ _ _ _ q176 _ q174) 0
                                                       (@Tropic.checked q9 q18 _ 29 rfl rfl) q88 :) :); (Tropic.Lin.finish q9 q18 true q13 true (Tropic.Pack.spot (Nat.pow 29 8)) (@Tropic.spot_intro _ _ 8 _ 29 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
                                                                                                           (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))) (Tropic.Pack.times
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))))
                                                                                                           (Tropic.Lin.plus _ _ _ _ _ q34 _ q158) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q178 :)
                                                     exact Classical.byContradiction q180)

variable (Z T : V.Flag)

theorem over_add_add : (X+Z).over (Y+T) ≤ X.over Y + Z.over T := by
  have e := tr_mono (show ((X+Z) ⊔ (Y+T)) ≤ (X ⊔ Y) + (Z ⊔ T) from
    sup_le (add_mono le_sup_left le_sup_left) (add_mono le_sup_right le_sup_right))
  simp only [over_eq,tr_add]
  rw [tr_add] at e; linarith

theorem over_inf_inf : (X ⊓ Z).over (Y ⊓ T) ≤ X.over Y + Z.over T :=
  (le_add_of_nonneg_right (over_nonneg ..)).trans (over_sort ..)

theorem over_sup_sup : (X ⊔ Z).over (Y ⊔ T) ≤ X.over Y + Z.over T :=
  (le_add_of_nonneg_left (over_nonneg ..)).trans (over_sort ..)

theorem d₁_add_add : (X + Z).d₁ (Y + T) ≤ X.d₁ Y + Z.d₁ T := by
  unfold d₁; rw [add_add_add_comm (X.over Y)]
  exact add_le_add (over_add_add ..) (over_add_add ..)

theorem d₁_inf_inf : (X ⊓ Z).d₁ (Y ⊓ T) ≤ X.d₁ Y + Z.d₁ T := by
  unfold d₁; rw [add_add_add_comm (X.over Y)]
  exact add_le_add (over_inf_inf ..) (over_inf_inf ..)

theorem d₁_sup_sup : (X ⊔ Z).d₁ (Y ⊔ T) ≤ X.d₁ Y + Z.d₁ T := by
  unfold d₁; rw [add_add_add_comm (X.over Y)]
  exact add_le_add (over_sup_sup ..) (over_sup_sup ..)

variable {X Y} {c : ℝˢ}

theorem over_le_of_le_shift (h : X ≤ Y.shift a ma) :
    X.over Y ≤ max (G.res a) 0 * V.dim := by
  refine (over_mono_left h Y).trans ?_
  obtain ⟨F,y,_⟩ := Y.ordered_frame
  rw [(y.shift _ ma).over y, ← F.sum_mass]
  (suffices q0 : ∀ (i : NSA.Obj.El F.index), max (Frame.Code.res (Frame.Code.shift y a ma) i - Frame.Code.res y i) 0 * Frame.mass F i ≤ max (Scale.res G a) 0 * Frame.mass F i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := F.index
      have q11 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@Frame.Code.legal_res G κ C V F (shift Y a ma) (Frame.Code.shift y a ma) q1 :); have q6 := (Plot.app (@Scale.legal_sub G q1)
        (Plot.app q5 q4) :); have q7 := (Plot.app (@Frame.Code.legal_res G κ C V F Y y q1) q4 :); have q8 := (Plot.app (@Scale.legal_max G q1) (Plot.app q6 q7) :); have q9 := (Plot.app q8 (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q1) :);
        (Plot.app (Plot.app (@Scale.legal_mul G q1) q9) (Plot.app (@Frame.legal_mass G κ C V F q1) q4) :)
      have q12 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => max (Frame.Code.res
        (Frame.Code.shift y a ma) i - Frame.Code.res y i) 0 * Frame.mass F i) q11
      have q13 := @Frame.small G κ C V F
      have q14 := @Scale.small_hFinite _ _ q13
      let q15 := @HFinset.univ q3 q14
      have q16 := @testable_sub _ (HFinset.pred q15) (@Scale.Small.testable _ _ q13)
      have q17 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q16
      have q18 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q13)
      have q19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q15)) (fun i => max (Frame.Code.res (Frame.Code.shift y a ma) i - Frame.Code.res y i) 0 * Frame.mass F i) q12
      have q23 := fun (q20 : Probe) (q21 : NSA.Obj.El q20.obj → NSA.Obj.El q3) (q22 : Plot q21) => Plot.app (@Frame.legal_mass G κ C V F q20) q22
      have q24 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Frame.mass F i) q23
      have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q15)) (fun i => Frame.mass F i) q24
      have q26 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q17 q18 _ (@instSupportCount q3 q15)
      have q27 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q19 (Sums.mul_left _ (max (Scale.res G a) 0) q25) True.intro q0)); intro
  rw [Frame.Code.res_shift, add_sub_cancel_left]

theorem d₁_le_of_bracket (l : X.shift (-a) ma.neg ≤ Y)
    (r : Y ≤ X.shift a ma) :
    X.d₁ Y ≤ max (G.res a) 0 * V.dim := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [x.d₁ y, ← F.sum_mass]
  (suffices q0 : ∀ (i : NSA.Obj.El F.index), |Frame.Code.res x i - Frame.Code.res y i| * Frame.mass F i ≤ max (Scale.res G a) 0 * Frame.mass F i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := F.index
      have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Frame.Code.legal_res G κ C V F X x q1) q4 :); have q6 := (Plot.app (@Frame.Code.legal_res G κ C V F Y y q1) q4 :);
        have q7 := (Plot.app (Plot.app (@Scale.legal_sub G q1) q5) q6 :); have q8 := (Plot.app (@Scale.legal_mul G q1) (Plot.app (@Scale.legal_abs G q1) q7) :); (Plot.app q8 (Plot.app (@Frame.legal_mass G κ C V F q1) q4) :)
      have q11 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        |Frame.Code.res x i - Frame.Code.res y i| * Frame.mass F i) q10
      have q12 := @Frame.small G κ C V F
      have q13 := @Scale.small_hFinite _ _ q12
      let q14 := @HFinset.univ q3 q13
      have q15 := @testable_sub _ (HFinset.pred q14) (@Scale.Small.testable _ _ q12)
      have q16 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q15
      have q17 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q12)
      have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q14)) (fun i => |Frame.Code.res x i - Frame.Code.res y i| * Frame.mass F i) q11
      have q22 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El q3) (q21 : Plot q20) => Plot.app (@Frame.legal_mass G κ C V F q19) q21
      have q23 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Frame.mass F i) q22
      have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q14)) (fun i => Frame.mass F i) q23
      have q25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ (@instSupportCount q3 q14)
      have q26 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q18 (Sums.mul_left _ (max (Scale.res G a) 0) q24) True.intro q0))
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|e
  · rw [← e]; simp
  apply mul_le_mul_of_nonneg_right _ e.le
  have p := ((x.shift _ ma.neg).le_iff y).mp l i e
  have q := (y.le_iff (x.shift _ ma)).mp r i e
  simp only [Frame.Code.val_shift] at p q
  simp only [Frame.Code.res_eq]; (set_option backward.isDefEq.respectTransparency false in
                                  let qq2 := Scale.res G (x.val i) - Scale.res G (y.val i)
                                  let qq3 := |qq2|
                                  have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                  let qq7 := |Scale.R.val qq2|
                                  let qq8 := @Tropic.Op.sub qq6 qq7 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Scale.res G a)) (@Scale.R.val G 0))
                                  let qq9 := Scale.R.val (Scale.res G (y.val i))
                                  let qq10 := Scale.R.val (Scale.res G (x.val i))
                                  let qq11 := qq10 - qq9
                                  let qq12 := Tropic.Op.neg qq6 qq11
                                  let qq13 := @Tropic.Basis.mk qq6 39 (@Tropic.fork qq6 11 (@Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq11) (Tropic.fork qq6 1 (fun h => qq9) fun h => qq10)) (Tropic.fork qq6 3
                                    (fun h => qq12) (Tropic.fork qq6 4 (fun h => Tropic.Step.zero qq6) fun h => Tropic.Op.sub qq6 qq7 qq12))) (@Tropic.fork qq6 8 (@Tropic.fork qq6 6 (fun h => qq7) (@Tropic.fork qq6 7 (fun (h : ℕ) =>
                                    @Tropic.Op.sub qq6 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Scale.res G a)) (@Scale.R.val G 0)) (Scale.R.val (Scale.res G a))) (fun h => Scale.R.val (Scale.res G a)))) (@Tropic.fork qq6 9 (fun
                                    (h : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Scale.res G a)) (@Scale.R.val G 0)) (Tropic.fork qq6 10 (fun h => qq8) fun h => x.val i)))) (Tropic.fork qq6 17 (Tropic.fork qq6 14
                                    (Tropic.fork qq6 12 (fun h => a) (Tropic.fork qq6 13 (fun h => x.val i + a) fun h => Tropic.Op.sub qq6 (y.val i) (x.val i + a))) (Tropic.fork qq6 15 (fun h => y.val i) (Tropic.fork qq6 16 (fun h =>
                                    x.val i - qq10) fun h => y.val i - qq9))) (Tropic.fork qq6 20 (Tropic.fork qq6 18 (fun h => a - Scale.R.val (Scale.res G a)) (Tropic.fork qq6 19 (fun h => Tropic.Op.sub qq6 qq7 qq11) fun h => -a))
                                    (Tropic.fork qq6 21 (fun h => x.val i + -a) (Tropic.fork qq6 22 (fun h => Tropic.Op.sub qq6 (x.val i + -a) (y.val i)) fun h => Tropic.Step.one qq6)))))
                                  have qq14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq13 0 qq11 39 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 1 qq9 39 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 2 qq10 39 rfl rfl)
                                    (Tropic.Op.subRow qq6 qq10 qq9)
                                  have qq15 := Tropic.spot_intro qq6 qq13 4 (Tropic.Step.zero qq6) 39 rfl rfl
                                  have qq16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq13 3 qq12 39 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 0 qq11 39 rfl rfl) _ _ qq15 (Tropic.Op.negRow qq6 qq11)
                                  have qq17 := Tropic.Lin.rzPlus _ _ _ qq14 _ (Tropic.Lin.rzNeg _ _ _ qq16)
                                  have qq18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 7 _ 39 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq13 8 _ 39 rfl rfl) _ _
                                    (@Tropic.spot_intro qq6 qq13 9 _ 39 rfl rfl) (@Tropic.Op.subRow qq6 _ _))) _ (@Tropic.Lin.rzNeg qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 qq8 _ (@Tropic.spot_intro qq6 qq13 10 qq8 39 rfl rfl) _ _
                                    (@Tropic.spot_intro qq6 qq13 9 _ 39 rfl rfl) qq7 _ (@Tropic.spot_intro qq6 qq13 6 qq7 39 rfl rfl) (@Tropic.Op.subRow qq6 qq7 _)))
                                  have qq19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 5 _ 39 rfl rfl) qq12 _ (Tropic.spot_intro qq6 qq13 3 qq12 39 rfl rfl) qq7 _
                                    (@Tropic.spot_intro qq6 qq13 6 qq7 39 rfl rfl) (@Tropic.Op.subRow qq6 qq7 qq12)) _ qq18
                                  have qq20 := Tropic.spot_intro qq6 qq13 18 (a - Scale.R.val (Scale.res G a)) 39 rfl rfl
                                  have qq21 := Tropic.spot_intro qq6 qq13 8 (Scale.R.val (Scale.res G a)) 39 rfl rfl
                                  have qq22 := Tropic.Op.subRow qq6 a (Scale.R.val (Scale.res G a))
                                  have qq23 := Tropic.Lin.radd _ _ _ _ qq20 _ _ qq21 _ _ (Tropic.spot_intro qq6 qq13 12 a 39 rfl rfl) qq22
                                  have qq24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 17 _ 39 rfl rfl) qq9 _ (Tropic.spot_intro qq6 qq13 1 qq9 39 rfl rfl) _ _
                                    (@Tropic.spot_intro qq6 qq13 15 _ 39 rfl rfl) (@Tropic.Op.subRow qq6 _ qq9))) _ qq23
                                  have qq25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 16 _ 39 rfl rfl) qq10 _ (Tropic.spot_intro qq6 qq13 2 qq10 39 rfl rfl) _ _
                                    (@Tropic.spot_intro qq6 qq13 11 _ 39 rfl rfl) (@Tropic.Op.subRow qq6 _ qq10)) _ qq24
                                  have qq26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 11 _ 39 rfl rfl) a _ (@Tropic.spot_intro qq6 qq13 12 a 39 rfl rfl) _ _
                                    (@Tropic.spot_intro qq6 qq13 13 _ 39 rfl rfl) rfl) _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 14 _ 39 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq13 13 _ 39 rfl rfl) _ _
                                    (@Tropic.spot_intro qq6 qq13 15 _ 39 rfl rfl) (@Tropic.Op.subRow qq6 _ _))) _ qq25
                                  have qq27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq17 _ qq19) _ qq26
                                  have qq28 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero qq6))
                                  have qq29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq8 _ qq27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq15 qq28)
                                  have qq31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq13 20 (-a) 39 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 12 a 39 rfl rfl) _ _ qq15 (Tropic.Op.negRow qq6 a)
                                  have qq32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 qq8 _ (Tropic.spot_intro qq6 qq13 10 qq8 39 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq13 9 _ 39 rfl rfl) qq7 _
                                    (@Tropic.spot_intro qq6 qq13 6 qq7 39 rfl rfl) (@Tropic.Op.subRow qq6 qq7 _))) _ qq31
                                  have qq33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 7 _ 39 rfl rfl) _ _ qq21 _ _ (@Tropic.spot_intro qq6 qq13 9 _ 39 rfl rfl)
                                    (@Tropic.Op.subRow qq6 _ _))) _ qq32
                                  have qq34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq6 qq13 _ (@Tropic.Lin.rzNeg qq6 qq13 _ qq14) _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 19 _ 39 rfl rfl) qq11 _
                                    (Tropic.spot_intro qq6 qq13 0 qq11 39 rfl rfl) qq7 _ (@Tropic.spot_intro qq6 qq13 6 qq7 39 rfl rfl) (@Tropic.Op.subRow qq6 qq7 qq11))) _ qq33
                                  have qq35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 11 _ 39 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 20 (-a) 39 rfl rfl) _ _
                                    (@Tropic.spot_intro qq6 qq13 21 _ 39 rfl rfl) rfl)) _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 22 _ 39 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq13 15 _ 39 rfl rfl) _ _
                                    (@Tropic.spot_intro qq6 qq13 21 _ 39 rfl rfl) (@Tropic.Op.subRow qq6 _ _))
                                  have qq36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 16 _ 39 rfl rfl) qq10 _ (Tropic.spot_intro qq6 qq13 2 qq10 39 rfl rfl) _ _
                                    (@Tropic.spot_intro qq6 qq13 11 _ 39 rfl rfl) (@Tropic.Op.subRow qq6 _ qq10))) _ (@Tropic.Lin.rzPlus qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 17 _ 39 rfl rfl) qq9 _
                                    (Tropic.spot_intro qq6 qq13 1 qq9 39 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq13 15 _ 39 rfl rfl) (@Tropic.Op.subRow qq6 _ qq9)) _ qq23)
                                  have qq37 := Tropic.Lin.rzPlus _ _ _ qq34 _ (Tropic.Lin.rzPlus _ _ _ qq35 _ qq36)
                                  have qq38 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero qq6))
                                  have qq39 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq8 _ qq37) (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq15 qq38)
                                  have qq40 := Tropic.spot_intro qq6 qq13 19 (Tropic.Op.sub qq6 qq7 qq11) 39 rfl rfl
                                  have qq42 := Tropic.Op.maxX qq6 (Scale.R.val (Scale.res G a)) (Tropic.Step.zero qq6)
                                  have qq43 := Tropic.Lin.ofGood _ _ true qq8 false _ _ (@Tropic.spot_intro qq6 qq13 7 _ 39 rfl rfl) qq42
                                  have qq46 := Tropic.spot_intro qq6 qq13 23 (Tropic.Step.one qq6) 39 rfl rfl
                                  have qq48 := Tropic.Op.leSub qq6 qq7 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Scale.res G a)) (@Scale.R.val G 0))
                                  let qq49 := Scale.R.val qq3
                                  let qq50 := Scale.R.val (max (Scale.res G a) 0)
                                  let qq54 := Tropic.Step.two qq6
                                  have qq58 := Tropic.Op.eqSub qq6 qq7 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Scale.res G a)) (@Scale.R.val G 0))
                                  have qq66 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) (Tropic.Step.one qq6) (y.val i - qq9)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Frame.Code.mod G κ C V F Y y i))
                                  have qq72 := Tropic.spot_intro qq6 qq13 22 (Tropic.Op.sub qq6 (x.val i + -a) (y.val i)) 39 rfl rfl
                                  have qq73 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 (x.val i + -a) (y.val i))) (Tropic.Op.leSub qq6 (x.val i + -a) (y.val i)) p
                                  have qq97 := Tropic.spot_intro qq6 qq13 14 (Tropic.Op.sub qq6 (y.val i) (x.val i + a)) 39 rfl rfl
                                  have qq98 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 (y.val i) (x.val i + a))) (Tropic.Op.leSub qq6 (y.val i) (x.val i + a)) q
                                  have qq105 := Tropic.spot_intro qq6 qq13 17 (y.val i - qq9) 39 rfl rfl
                                  have qq107 := Tropic.checked qq6 qq13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 39 10)))))) 39 rfl rfl
                                  have qq109 := fun (qq1 : ¬qq3 ≤ max (Scale.res G a) 0) => have qq53 := (fun (qq47 : Tropic.Good qq6 false false qq8) => have qq51 := (@Iff.mpr (qq49 ≤ qq50) (Tropic.Good qq6 true true qq8) qq48
                                    (Tropic.Step.of_zero _ _ true qq47) :); have qq52 := (Iff.mpr (@RTrop.le G qq3 (max (Scale.res G a) 0)) qq51 :); (qq1 qq52 :) :); have qq62 := (fun (qq57 : qq49 = qq50) => have qq59 := (@Iff.mp
                                    (qq49 = qq50) (Tropic.Good qq6 false false qq8) qq58 qq57 :); have qq60 := (@Iff.mpr (qq49 ≤ qq50) (Tropic.Good qq6 true true qq8) qq48 (Tropic.Step.of_zero _ _ true qq59) :); have qq61 := (Iff.mpr
                                    (@RTrop.le G qq3 (max (Scale.res G a) 0)) qq60 :); (qq1 qq61 :) :); have qq63 := (Tropic.Op.impApp _ _ (@Scale.R.gap G qq3 (max (Scale.res G a) 0)) (Iff.mpr (@Iff.refl _) qq62) :); have qq65 := (fun
                                    (qq56 : ¬Tropic.Cmp qq6 (Scale.v G) (Tropic.Step.one qq6) qq8) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (qq49 - qq50)) (@Iff.refl _) qq63 (@Iff.mpr _ _ (@Iff.refl _) qq56) :);
                                    have qq67 := (Tropic.Mag.weak _ _ _ _ _ _ qq46 _ _ (Tropic.spot_intro qq6 qq13 10 qq8 39 rfl rfl) (Classical.byContradiction qq65) (Tropic.Step.cmp_z _ _ _ _ qq66) (Tropic.Mag.rootMark qq6
                                    (Scale.v G)) :); have qq70 := (fun (qq45 : Tropic.Promo qq6 false qq8 (x.val i - qq10)) => have qq55 := (Tropic.Step.cmp_link _ qq54 _ _ (@Tropic.Step.promo_cmp qq6 qq8 _ _ qq45) qq53 :);
                                    have qq68 := (Tropic.Mag.plus _ _ _ _ qq67 _ (@Tropic.Mag.weak qq6 qq13 _ qq54 qq8 _ (Tropic.spot_intro qq6 qq13 10 qq8 39 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq13 16 _ 39 rfl rfl)
                                    (@Tropic.Step.promo_cmp qq6 qq8 _ _ qq45) qq53 (@Tropic.Mag.twoMark qq6 _)) :); have qq69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq6 qq13 16 _ 39 rfl rfl) _ _ qq46 (@Iff.mp _ _
                                    (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Frame.Code.mod G κ C V F X x i))) qq55 _ qq68 (@Tropic.checked qq6 qq13 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq69 :) :);
                                    have qq71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq6 qq13 16 _ 39 rfl rfl) qq70 :); have qq74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22)))
                                    (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq72 qq73) (Tropic.Pack.spot (Nat.pow 39 16)) qq71 :); have qq77 := (fun (qq75 : Tropic.Promo qq6 true qq8 (y.val i - qq9)) =>
                                    have qq76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq6 qq13 17 _ 39 rfl rfl) _ _ qq46 qq66 (@Tropic.Step.cmp_link qq6 qq54 qq8 _ (@Tropic.Step.promo_cmp qq6 qq8 _ _ qq75) qq53) _
                                    (@Tropic.Mag.plus qq6 qq13 _ _ qq67 _ (@Tropic.Mag.weak qq6 qq13 _ qq54 qq8 _ (Tropic.spot_intro qq6 qq13 10 qq8 39 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq13 17 _ 39 rfl rfl)
                                    (@Tropic.Step.promo_cmp qq6 qq8 _ _ qq75) qq53 (@Tropic.Mag.twoMark qq6 _))) (@Tropic.checked qq6 qq13 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq76 :) :); have qq78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                    (@Tropic.spot_intro qq6 qq13 17 _ 39 rfl rfl) qq77 :); have qq82 := (fun (qq79 : Tropic.Promo qq6 true qq8 (a - Scale.R.val (Scale.res G a))) => have qq80 := (Tropic.Step.cmp_link _ qq54 _ _
                                    (Tropic.Step.promo_cmp _ _ _ _ qq79) qq53 :); have qq81 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq20 _ _ qq46 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G a) ma)) qq80 _
                                    (@Tropic.Mag.plus qq6 qq13 _ _ qq67 _ (@Tropic.Mag.weak qq6 qq13 _ qq54 qq8 _ (Tropic.spot_intro qq6 qq13 10 qq8 39 rfl rfl) _ _ qq20 (Tropic.Step.promo_cmp _ _ _ _ qq79) qq53
                                    (@Tropic.Mag.twoMark qq6 _))) (@Tropic.checked qq6 qq13 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq81 :) :); have qq83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 39 17))) qq78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq20 qq82) :); have qq87 := (fun (qq85 : Tropic.Good qq6 true true qq8) => qq1 (@Iff.mpr _ _
                                    (@RTrop.le G qq3 (max (Scale.res G a) 0)) (@Iff.mpr _ _ qq48 qq85)) :); have qq89 := (fun (qq30 : Tropic.Good qq6 false false (Tropic.Op.sub qq6 qq7 qq11)) =>
                                    have qq41 := (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq40 (Tropic.Step.of_zero _ _ true qq30) :); have qq44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))) qq41
                                    (Tropic.Pack.spot (Nat.pow 39 7)) qq43 :); have qq84 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq39 _ qq44) _ (Tropic.Lin.plus _ _ _ _ _ qq74 _ qq83) :);
                                    (Tropic.Lin.finish qq6 qq13 true qq8 true (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.spot_intro qq6 qq13 10 qq8 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 20)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 21))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot
                                    (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))))))) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.spot
                                    (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 39 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))))) qq84 0 (@Tropic.checked qq6 qq13 _ 39 rfl rfl) qq87 :) :); have qq90 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq6 qq7 qq12) true
                                    (Tropic.Op.maxComp qq6 qq11 qq12 qq89) :); have qq91 := (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (@Tropic.spot_intro qq6 qq13 5 _ 39 rfl rfl) qq90 :); have qq92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 39 5))) qq91 (Tropic.Pack.spot (Nat.pow 39 7)) qq43 :); have qq95 := (fun (qq93 : Tropic.Promo qq6 true qq8 (x.val i - qq10)) => have qq94 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (@Tropic.spot_intro qq6 qq13 16 _ 39 rfl rfl) _ _ qq46 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Frame.Code.mod G κ C V F X x i))) (@Tropic.Step.cmp_link qq6 qq54 qq8 _
                                    (@Tropic.Step.promo_cmp qq6 qq8 _ _ qq93) qq53) _ (@Tropic.Mag.plus qq6 qq13 _ _ qq67 _ (@Tropic.Mag.weak qq6 qq13 _ qq54 qq8 _ (Tropic.spot_intro qq6 qq13 10 qq8 39 rfl rfl) _ _
                                    (@Tropic.spot_intro qq6 qq13 16 _ 39 rfl rfl) (@Tropic.Step.promo_cmp qq6 qq8 _ _ qq93) qq53 (@Tropic.Mag.twoMark qq6 _))) (@Tropic.checked qq6 qq13 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq94 :) :);
                                    have qq96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq6 qq13 16 _ 39 rfl rfl) qq95 :); have qq99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))
                                    (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq97 qq98) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))) qq96 :); have qq103 := (fun (qq4 : ¬Tropic.Promo qq6 false qq8 (y.val i - qq9)) =>
                                    have qq100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 17)) (@Tropic.Lin.ofNotPromo qq6 qq13 qq8 _ _ _ (@Tropic.spot_intro qq6 qq13 17 _ 39 rfl rfl) qq4) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 39 18))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq20 qq82) :); have qq101 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq29 _ qq92) _ (Tropic.Lin.plus _ _ _ _ _ qq99 _ qq100) :);
                                    (Tropic.Lin.finish qq6 qq13 true qq8 true (Tropic.Pack.spot (Nat.pow 39 10)) (@Tropic.spot_intro qq6 _ 10 qq8 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16))
                                    (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17))
                                    (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 8)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.spot
                                    (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 39 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))))) qq101 0 (@Tropic.checked qq6 qq13 _ 39 rfl rfl) qq87 :) :); have qq104 := (Tropic.Step.promo_cmp _ _ _ _
                                    (Classical.byContradiction qq103) :); have qq106 := (Tropic.Mag.plus _ _ _ _ qq67 _ (@Tropic.Mag.weak qq6 qq13 _ qq54 qq8 _ (Tropic.spot_intro qq6 qq13 10 qq8 39 rfl rfl) _ _ qq105 qq104 qq53
                                    (@Tropic.Mag.twoMark qq6 _)) :); have qq108 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq105 _ _ qq46 qq66 (Tropic.Step.cmp_link _ qq54 _ _ qq104 qq53) _ qq106 qq107 :); (Tropic.Mag.finish _ _ qq108 :)
                                  exact Classical.byContradiction qq109)

theorem box.d₁_zero (hx : X.box c) (mc : G.Mod c) :
    X.d₁ 0 ≤ max (G.res c) 0 * V.dim := by
  obtain ⟨h,k⟩ := (within_iff _ _ _ mc.neg mc).mp hx
  rw [d₁_comm]
  exact d₁_le_of_bracket (ma := mc) (zero_shift.trans_le h) (k.trans_eq zero_shift.symm)

theorem abs_tr_sub_le : |Z.tr - T.tr| ≤ Z.d₁ T :=
  abs_sub_le_iff.mpr ⟨(Z.tr_sub_le_over T).trans (over_le_d₁ ..),
    (T.tr_sub_le_over Z).trans ((over_le_d₁ ..).trans_eq (d₁_comm ..))⟩

theorem box.pair_bound (hx : X.box c) (hy : Y.box c) (n : 0 ≤ c)
    (m : G.Mod c) :
    |X.pair Y| ≤ G.res c ^ 2 * V.dim := by
  have e := hy.pair_lip X 0 m
  rw [zero_pair,sub_zero] at e
  have k := hx.d₁_zero m
  have p : 0 ≤ G.res c := by (set_option backward.isDefEq.respectTransparency false in
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Scale.R.val (Scale.res G c)
                              let q6 := c - q5
                              let q7 := Tropic.Step.one q4
                              let q8 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5
                              let q9 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q7) fun h => q8)) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h => c)
                                fun h => Tropic.Step.zero q4)) }
                              have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 c 9 rfl rfl) (Tropic.Op.subRow q4 c q5)
                              have q11 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q9 4 c 9 rfl rfl) n
                              let q23 := Tropic.Step.two q4
                              have q25 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5))
                              have q33 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q7 q6) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G c) m)
                              have q37 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 q8 _ (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) q5 _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) _ _
                                (@Tropic.spot_intro q4 q9 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q5)))
                              have q38 := Tropic.spot_intro q4 q9 5 (Tropic.Step.zero q4) 9 rfl rfl
                              have q46 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                              have q48 := fun (q1 : ¬0 ≤ Scale.res G c) => have q16 := (fun (q15 : Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q15) :); have q18 := (fun (q2 : ¬Tropic.Promo q4 true q5 q6) =>
                                have q12 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) q2 :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q11 (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 9 0))) q12 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q10) _ q13 :); (Tropic.Lin.finish q4 q9 true q5 false (Tropic.Pack.spot (Nat.pow 9 3))
                                (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q14 0 (@Tropic.checked q4 q9 _ 9 rfl rfl) q16 :) :);
                                have q19 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18) :); have q22 := (fun (q20 : Tropic.Good q4 false false q5) => have q21 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0
                                (Scale.res G c)) (Tropic.Step.of_zero q4 q5 false q20) :); (q1 q21 :) :); have q29 := (fun (q26 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5) => have q27 := (Tropic.Step.of_zero q4 q5 false (@Iff.mp _ _
                                (@Tropic.Op.eqZero q4 q5) q26) :); have q28 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (Scale.res G c)) q27 :); (q1 q28 :) :); have q30 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0
                                (Scale.res G c)) (Iff.mpr q25 q29) :); have q32 := (fun (q24 : ¬Tropic.Cmp q4 (Scale.v G) q7 q8) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q8) (@Iff.refl _) q30 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                                have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33)
                                (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q35 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) q19 q22 (Tropic.Mag.twoMark q4
                                (Scale.v G)) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) :); have q43 := (fun (q36 : ¬Tropic.Cmp q4 q23 q8 q5) =>
                                have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))
                                (Tropic.Lin.ofGood _ _ false q8 true _ _ q38 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q39 :); (Tropic.Lin.finish q4 q9 false q8 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl)
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))))
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q4 q9 _ 9 rfl rfl) q41 :) :);
                                have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) (Classical.byContradiction q43) q41 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                have q45 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q35 _ q44) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) _ _
                                (Tropic.spot_intro q4 q9 1 q7 9 rfl rfl) q33 (Tropic.Step.cmp_link _ q23 _ _ q19 q22) _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :)
                              exact Classical.byContradiction q48)
  rw [max_eq_left p] at k
  rw [sq,mul_assoc]; exact e.trans (mul_le_mul_of_nonneg_left k p)

/-- Varying a multiplier. -/
theorem box.d₁_scale_le (hx : X.box c) (mc : G.Mod c) :
    (X.scale a ma).d₁ (X.scale b mb) ≤
      |G.res a - G.res b| * G.res c * V.dim := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.scale _ ma).d₁ (x.scale _ mb), ← F.sum_mass]
  (suffices q0 : ∀ (i : NSA.Obj.El F.index), |Frame.Code.res (Frame.Code.scale x a ma) i - Frame.Code.res (Frame.Code.scale x b mb) i| * Frame.mass F i ≤ |Scale.res G a - Scale.res G b| * Scale.res G c * Frame.mass F i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := F.index
      have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@Frame.Code.legal_res G κ C V F (Flag.scale X a ma) (Frame.Code.scale x a ma) q1 :); have q6 := (Plot.app (@Scale.legal_sub G q1)
        (Plot.app q5 q4) :); have q7 := (@Frame.Code.legal_res G κ C V F (Flag.scale X b mb) (Frame.Code.scale x b mb) q1 :); have q8 := (Plot.app (@Scale.legal_abs G q1) (Plot.app q6 (Plot.app q7 q4)) :);
        (Plot.app (Plot.app (@Scale.legal_mul G q1) q8) (Plot.app (@Frame.legal_mass G κ C V F q1) q4) :)
      have q11 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => |Frame.Code.res
        (Frame.Code.scale x a ma) i - Frame.Code.res (Frame.Code.scale x b mb) i| * Frame.mass F i) q10
      have q12 := @Frame.small G κ C V F
      have q13 := @Scale.small_hFinite _ _ q12
      let q14 := @HFinset.univ q3 q13
      have q15 := @testable_sub _ (HFinset.pred q14) (@Scale.Small.testable _ _ q12)
      have q16 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q15
      have q17 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q12)
      have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q14)) (fun i => |Frame.Code.res (Frame.Code.scale x a ma) i - Frame.Code.res
        (Frame.Code.scale x b mb) i| * Frame.mass F i) q11
      have q22 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El q3) (q21 : Plot q20) => Plot.app (@Frame.legal_mass G κ C V F q19) q21
      have q23 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Frame.mass F i) q22
      have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q14)) (fun i => Frame.mass F i) q23
      have q25 := Sums.mul_left _ (|Scale.res G a - Scale.res G b| * Scale.res G c) q24
      have q26 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ (@instSupportCount q3 q14)
      have q27 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q18 q25 True.intro q0))
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|e
  · rw [← e]; simp
  apply mul_le_mul_of_nonneg_right _ e.le
  rw [Frame.Code.res_scale,Frame.Code.res_scale, ← sub_mul,abs_mul]
  exact mul_le_mul (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := max (Scale.res G b) 0
                        let q3 := max (Scale.res G a) 0 - q2
                        let q4 := |q3|
                        have q5 := @Scale.instIsStrictOrderedRingR G
                        let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                        let q7 := Tropic.Op.sub q6 (max (Scale.res G a) 0) (Scale.res G a)
                        let q8 := Tropic.Op.sub q6 q2 (Scale.res G b)
                        let q9 := Tropic.Op.sub q6 q4 q3
                        let q10 := Tropic.Op.sub q6 q4 |Scale.res G a - Scale.res G b|
                        let q11 := Tropic.Step.zero q6
                        let q12 := Tropic.Op.neg q6 q3
                        let q13 := Tropic.Op.sub q6 q4 q12
                        let q14 : (Tropic.Basis q6) := { base := 57, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Scale.res G a) (Tropic.fork q6 2 (fun h => max (Scale.res G a) 0)
                                                           (Tropic.fork q6 3 (fun h => q8) fun h => Scale.res G b))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2) fun h => q3) (Tropic.fork q6 7 (fun h => q9) (Tropic.fork q6 8 (fun h =>
                                                           q4) fun h => Scale.res G a - Scale.res G b)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h =>
                          Tropic.Op.sub q6 |Scale.res G a - Scale.res G b| (Scale.res G a - Scale.res G b)) fun h => |Scale.res G a - Scale.res G b|) (Tropic.fork q6 12 (fun h => q10) (Tropic.fork q6 13 (fun h => Tropic.Op.sub q6 (max
                          (Scale.res G a) 0) q11) fun h => q11))) (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q2 q11) fun h => Tropic.Op.neg q6 (Scale.res G a - Scale.res G b)) (Tropic.fork q6 17 (fun h =>
                          Tropic.Op.sub q6 |Scale.res G a - Scale.res G b| (Tropic.Op.neg q6 (Scale.res G a - Scale.res G b))) (Tropic.fork q6 18 (fun h => q12) fun h => q13)))) }
                        have q15 := Tropic.spot_intro q6 q14 4 (Scale.res G b) 57 rfl rfl
                        have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 3 q8 57 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q6 q14 5 q2 57 rfl rfl) (Tropic.Op.subRow q6 q2 (Scale.res G b))
                        have q17 := Tropic.spot_intro q6 q14 2 (max (Scale.res G a) 0) 57 rfl rfl
                        have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 6 q3 57 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 q2 57 rfl rfl) _ _ q17 (Tropic.Op.subRow q6 (max (Scale.res G a) 0) q2)
                        have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.rzNeg _ _ _ q18)
                        have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 57 rfl rfl)
                          (@Tropic.Op.subRow _ _ _)) _ q19
                        have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 10 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 9 _ 57 rfl rfl) _ _
                          (@Tropic.spot_intro q6 q14 11 _ 57 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q10 _ (@Tropic.spot_intro q6 q14 12 q10 57 rfl rfl) _ _
                          (@Tropic.spot_intro q6 q14 11 _ 57 rfl rfl) q4 _ (@Tropic.spot_intro q6 q14 8 q4 57 rfl rfl) (@Tropic.Op.subRow q6 q4 _)))
                        have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.radd q6 q14 q9 _ (@Tropic.spot_intro q6 q14 7 q9 57 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 6 q3 57 rfl rfl) q4 _
                          (@Tropic.spot_intro q6 q14 8 q4 57 rfl rfl) (@Tropic.Op.subRow q6 q4 q3)) _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 9 _ 57 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q6 q14 1 _ 57 rfl rfl)
                          (@Tropic.Op.subRow q6 _ _))) _ q21
                        have q23 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
                        have q25 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 15 _ 57 rfl rfl) q11 _ (@Tropic.spot_intro q6 q14 14 q11 57 rfl rfl) q2 _
                          (Tropic.spot_intro q6 q14 5 q2 57 rfl rfl) (@Tropic.Op.subRow q6 q2 q11))) 2
                        have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 13 _ 57 rfl rfl) q11 _ (@Tropic.spot_intro q6 q14 14 q11 57 rfl rfl) _ _ q17
                          (@Tropic.Op.subRow q6 _ q11)) 2) _ q25
                        have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q14 _ (Tropic.Lin.rzNeg _ _ _ q18) 2) _ (@Tropic.Lin.rzTimes q6 q14 _ (@Tropic.Lin.radd q6 q14 q9 _ (@Tropic.spot_intro q6 q14 7 q9 57 rfl rfl) q3 _
                          (Tropic.spot_intro q6 q14 6 q3 57 rfl rfl) q4 _ (@Tropic.spot_intro q6 q14 8 q4 57 rfl rfl) (@Tropic.Op.subRow q6 q4 q3)) 2)
                        have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 16 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 9 _ 57 rfl rfl) q11 _ (@Tropic.spot_intro q6 q14 14 q11 57 rfl rfl)
                          (@Tropic.Op.negRow q6 _)) _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 10 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 9 _ 57 rfl rfl) _ _
                          (@Tropic.spot_intro q6 q14 11 _ 57 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                        have q29 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q10 _ (Tropic.spot_intro q6 q14 12 q10 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 11 _ 57 rfl rfl) q4 _
                          (@Tropic.spot_intro q6 q14 8 q4 57 rfl rfl) (@Tropic.Op.subRow q6 q4 _))) 2
                        have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 17 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 16 _ 57 rfl rfl) _ _
                          (@Tropic.spot_intro q6 q14 11 _ 57 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q29
                        have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30)
                        have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q11)
                        have q33 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q14 14 q11 57 rfl rfl) q32
                        have q34 := Tropic.spot_intro q6 q14 13 (Tropic.Op.sub q6 (max (Scale.res G a) 0) q11) 57 rfl rfl
                        have q39 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q14 15 _ 57 rfl rfl) (Tropic.Op.maxY q6 (Scale.res G b) q11)
                        have q40 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 15)) q39 2
                        let q42 := Tropic.Step.two q6
                        have q44 := Tropic.Op.leSub q6 q4 (|Scale.res G a - Scale.res G b|)
                        have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q7 _ (Tropic.spot_intro q6 q14 0 q7 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 1 _ 57 rfl rfl) _ _ q17
                          (@Tropic.Op.subRow q6 _ _))) _ q16
                        have q50 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q12 _ (@Tropic.spot_intro q6 q14 18 q12 57 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 6 q3 57 rfl rfl) q11 _
                          (Tropic.spot_intro q6 q14 14 q11 57 rfl rfl) (@Tropic.Op.negRow q6 q3)))
                        have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 19 q13 57 rfl rfl) _ _ (Tropic.spot_intro q6 q14 18 q12 57 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q4 57 rfl rfl) (Tropic.Op.subRow q6 q4 q12)
                        have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 9 _ 57 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q6 q14 1 _ 57 rfl rfl)
                          (@Tropic.Op.subRow q6 _ _)))
                        have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 17 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 16 _ 57 rfl rfl) _ _
                          (@Tropic.spot_intro q6 q14 11 _ 57 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q10 _ (Tropic.spot_intro q6 q14 12 q10 57 rfl rfl) _ _
                          (@Tropic.spot_intro q6 q14 11 _ 57 rfl rfl) q4 _ (Tropic.spot_intro q6 q14 8 q4 57 rfl rfl) (@Tropic.Op.subRow q6 q4 _)))
                        have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 16 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 9 _ 57 rfl rfl) q11 _ (Tropic.spot_intro q6 q14 14 q11 57 rfl rfl)
                          (@Tropic.Op.negRow q6 _)) _ q53
                        have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q49 _ q50) _ (Tropic.Lin.rzPlus _ _ _ q52 _ q54)
                        have q58 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ q34 q11 _ (Tropic.spot_intro q6 q14 14 q11 57 rfl rfl) _ _ q17 (@Tropic.Op.subRow q6 _ q11))) 2
                        have q59 := Tropic.Lin.rzPlus _ _ _ q58 _ (@Tropic.Lin.rzTimes q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 15 _ 57 rfl rfl) q11 _ (Tropic.spot_intro q6 q14 14 q11 57 rfl rfl) q2 _
                          (Tropic.spot_intro q6 q14 5 q2 57 rfl rfl) (@Tropic.Op.subRow q6 q2 q11)) 2)
                        have q60 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q12 _ (Tropic.spot_intro q6 q14 18 q12 57 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 6 q3 57 rfl rfl) q11 _
                          (Tropic.spot_intro q6 q14 14 q11 57 rfl rfl) (@Tropic.Op.negRow q6 q3))) 2
                        have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q14 _ q18 2) _ q60
                        have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 10 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 9 _ 57 rfl rfl) _ _
                          (@Tropic.spot_intro q6 q14 11 _ 57 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q30
                        have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.rzTimes q6 q14 _ q51 2) _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 16 _ 57 rfl rfl) _ _
                          (@Tropic.spot_intro q6 q14 9 _ 57 rfl rfl) q11 _ (Tropic.spot_intro q6 q14 14 q11 57 rfl rfl) (@Tropic.Op.negRow q6 _))) _ q62
                        have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q59 _ q61) _ q63
                        have q65 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q11)
                        have q66 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q14 14 q11 57 rfl rfl) q65
                        have q67 := Tropic.Lin.ofGood _ _ true q10 false _ _ q34 (Tropic.Op.maxY q6 (Scale.res G a) q11)
                        have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 13)) q67 2
                        have q69 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14))) q66 _ q68
                        have q70 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q64) _ q69
                        have q71 := Tropic.spot_intro q6 q14 15 (Tropic.Op.sub q6 q2 q11) 57 rfl rfl
                        have q77 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q14 10 _ 57 rfl rfl) (@Tropic.Op.maxX q6 _ _)
                        have q78 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q14 17 _ 57 rfl rfl) (@Tropic.Op.maxY q6 _ _)
                        have q79 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 10)) q77 (Tropic.Pack.spot (Nat.pow 57 17)) q78
                        have q101 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q6 q14 17 _ 57 rfl rfl) (@Tropic.Op.maxY q6 _ _)
                        have q121 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q6 q14 3 q8 57 rfl rfl) (Tropic.Op.maxX q6 (Scale.res G b) q11)
                        have q137 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q6 q14 0 q7 57 rfl rfl) (Tropic.Op.maxX q6 (Scale.res G a) q11)
                        have q138 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q10 _ q55) (Tropic.Pack.spot (Nat.pow 57 0)) q137
                        have q155 := fun (q1 : ¬q4 ≤ |Scale.res G a - Scale.res G b|) => have q46 := (fun (q43 : Tropic.Good q6 false false q10) => have q45 := (@Iff.mpr _ (Tropic.Good q6 true true q10) q44
                          (Tropic.Step.of_zero _ _ true q43) :); (q1 q45 :) :); have q82 := (fun (q81 : Tropic.Good q6 true true q10) => q1 (@Iff.mpr _ _ q44 q81) :); have q99 := (fun (q97 : ¬Tropic.Good q6 true false q10) => q1
                          (@Iff.mpr _ _ q44 (@Tropic.Step.sign_cover q6 q10 q97)) :); have q100 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q14 12 q10 57 rfl rfl) (Classical.byContradiction q99) :);
                          have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 17)) q101 (Tropic.Pack.spot (Nat.pow 57 12)) q100 :); have q117 := (fun (q24 : ¬Tropic.Good q6 false false q7) =>
                          have q35 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 (max (Scale.res G a) 0) q11) true (Tropic.Op.maxComp q6 (Scale.res G a) q11 q24) :); have q36 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 57 13))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q34 q35) 2 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 14)) q33 _ q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _
                          (Tropic.Lin.ofZero _ _ true q10 _ q31) _ q37 :); have q84 := (fun (q74 : ¬Tropic.Cmp q6 q42 q10 q9) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 7 q9 57 rfl rfl) q74 :);
                          have q76 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 7))) q75 2 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q40 _ q76) _ q79 :);
                          (Tropic.Lin.finish q6 q14 true q10 true (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.spot_intro q6 q14 12 q10 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 13)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) 2) (Tropic.Pack.times
                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5))))) 2)) (Tropic.Pack.plus
                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))) 2)
                          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 7)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) 2))) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 16)) (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14)))) (Tropic.Pack.swap (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 17)) (Tropic.Pack.spot (Nat.pow 57 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.spot (Nat.pow 57 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 14))
                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 13))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 15)) 2) (Tropic.Pack.times (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot (Nat.pow 57 17))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q80) 1
                          (@Tropic.checked q6 q14 _ 57 rfl rfl) q82 :) :); have q85 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q84) q46 :); have q86 := (Tropic.Step.of_zero _ q13 true (Tropic.Op.maxComp q6 q3 q12 q85) :);
                          have q87 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q14 19 q13 57 rfl rfl) q86 :); have q88 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 19))) q87 2 :);
                          have q91 := (fun (q57 : ¬Tropic.Good q6 false false q8) => have q72 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q2 q11) true (Tropic.Op.maxComp q6 (Scale.res G b) q11 q57) :); have q73 := (Tropic.Lin.times _ _ _ _
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q71 q72) 2 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q73 _ q88) _ q79 :);
                          (Tropic.Lin.finish q6 q14 true q10 true (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.spot_intro q6 q14 12 q10 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 13)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))) 2)
                          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5)))) 2)) (Tropic.Pack.plus
                          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) 2) (Tropic.Pack.times
                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14))))) 2))) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 19)) (Tropic.Pack.spot (Nat.pow 57 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) 2)
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 16)) (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14))))) (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 17)) (Tropic.Pack.spot (Nat.pow 57 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))))) (Tropic.Pack.times (Tropic.Pack.swap
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.spot (Nat.pow 57 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8))))) 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 13)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15))) 2)
                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 19))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot (Nat.pow 57 17))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q89) 1
                          (@Tropic.checked q6 q14 _ 57 rfl rfl) q82 :) :); have q93 := (fun (q56 : Tropic.Cmp q6 q42 q7 q8) => Tropic.Step.cmp_link _ _ _ _ q56 q24 (Classical.byContradiction q91) :);
                          have q94 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 3 q8 57 rfl rfl) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q55) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 3))) q94 :); have q106 := (fun (q104 : Tropic.Good q6 true true q7) => have q105 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q6 (Scale.res G a) q11) q104 :); (q24 q105 :) :);
                          have q108 := (fun (q48 : ¬Tropic.Cmp q6 q42 q7 q13) => have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 19 q13 57 rfl rfl) q48 :); have q103 := (Tropic.Lin.plus _ _ _ _
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 19))) q96 _ q102 :); (Tropic.Lin.finish q6 q14 true q7 true (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.spot_intro q6 q14 0 q7 57 rfl rfl) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5))))) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 57 19)) (Tropic.Pack.spot (Nat.pow 57 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 9))
                          (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 16)) (Tropic.Pack.spot (Nat.pow 57 9)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 17)) (Tropic.Pack.spot (Nat.pow 57 16)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.spot (Nat.pow 57 11))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 8))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 19))) (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 57 17)) (Tropic.Pack.spot (Nat.pow 57 12))))) (Tropic.Lin.plus _ _ _ _ _ q95 _ q103) 0 (@Tropic.checked q6 q14 _ 57 rfl rfl) q106 :) :); have q110 := (fun (q47 : ¬Tropic.Good q6 false false q9) =>
                          Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q24 (Tropic.Op.maxComp q6 q3 q12 q47) :); have q112 := (fun (q41 : Tropic.Cmp q6 q42 q10 q9) => Tropic.Step.cmp_link _ _ _ _ q41 q46
                          (Classical.byContradiction q110) :); have q113 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 7 q9 57 rfl rfl) q112 :); have q114 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 7))) q113 2 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q40 _ q114) _ q79 :); (Tropic.Lin.finish q6 q14 true q10 true (Tropic.Pack.spot (Nat.pow 57 12))
                          (Tropic.spot_intro q6 q14 12 q10 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 57 13)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 57 15)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 57 7)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 57 16)) (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot
                          (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 17)) (Tropic.Pack.spot
                          (Nat.pow 57 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.spot
                          (Nat.pow 57 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 14)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 13))) 2)))
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 15)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 57 10)) (Tropic.Pack.spot (Nat.pow 57 17))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q115) 1 (@Tropic.checked q6 q14 _ 57 rfl rfl) q82 :) :); have q118 := (Tropic.Step.of_zero _ _ true
                          (Classical.byContradiction q117) :); have q119 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q14 0 q7 57 rfl rfl) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 0))) q119 :); have q131 := (fun (q126 : ¬Tropic.Cmp q6 q42 q10 q9) => have q127 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 7 q9 57 rfl rfl) q126 :);
                          have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 7))) q127 (Tropic.Pack.spot (Nat.pow 57 10)) q77 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                          (Nat.pow 57 3)) q121 _ q128 :); (Tropic.Lin.finish q6 q14 true q10 true (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.spot_intro q6 q14 12 q10 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 57 7)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 9)) (Tropic.Pack.spot
                          (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot (Nat.pow 57 9)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.spot (Nat.pow 57 11))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 57 7))) (Tropic.Pack.spot (Nat.pow 57 10))))) (Tropic.Lin.plus _ _ _ _ _ q120 _ q129) 0 (@Tropic.checked q6 q14 _ 57 rfl rfl) q82 :) :); have q132 := (Tropic.Step.cmp_link _ _ _ _
                          (Classical.byContradiction q131) q46 :); have q133 := (Tropic.Step.of_zero _ q13 true (Tropic.Op.maxComp q6 q3 q12 q132) :); have q134 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                          (Tropic.spot_intro q6 q14 19 q13 57 rfl rfl) q133 :); have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 19))) q134 (Tropic.Pack.spot (Nat.pow 57 17)) q78 :); have q140 := (fun
                          (q124 : Tropic.Good q6 false false q8) => have q125 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q14 3 q8 57 rfl rfl) (Tropic.Step.of_zero _ _ true q124) :); have q136 := (Tropic.Lin.plus _ _ _ _
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 3))) q125 _ q135 :); (Tropic.Lin.finish q6 q14 true q10 true (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.spot_intro q6 q14 12 q10 57 rfl rfl) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5))))) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 57 19)) (Tropic.Pack.spot (Nat.pow 57 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 9))
                          (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 16)) (Tropic.Pack.spot (Nat.pow 57 9)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 17)) (Tropic.Pack.spot (Nat.pow 57 16)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.spot (Nat.pow 57 11))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 8))))))))) (Tropic.Pack.spot (Nat.pow 57 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 57 19))) (Tropic.Pack.spot (Nat.pow 57 17))))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q136) 0 (@Tropic.checked q6 q14 _ 57 rfl rfl) q82 :) :); have q141 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q2 q11) true
                          (Tropic.Op.maxComp q6 (Scale.res G b) q11 q140) :); have q142 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q71 q141) 2 :); have q148 := (fun
                          (q123 : ¬Tropic.Good q6 false false q9) => have q143 := (Tropic.Step.of_zero _ q13 true (Tropic.Op.maxComp q6 q3 q12 q123) :); have q144 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                          (Tropic.spot_intro q6 q14 19 q13 57 rfl rfl) q143 :); have q145 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 19))) q144 2 :); have q146 := (Tropic.Lin.plus _ _ _ _ _
                          (Tropic.Lin.plus _ _ _ _ _ q142 _ q145) _ q79 :); (Tropic.Lin.finish q6 q14 true q10 true (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.spot_intro q6 q14 12 q10 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 13)) (Tropic.Pack.spot (Nat.pow 57 14)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 5)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 14))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 19)) (Tropic.Pack.spot (Nat.pow 57 18)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 16)) (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 57 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 57 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 17)) (Tropic.Pack.spot (Nat.pow 57 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 57 11))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.spot (Nat.pow 57 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 57 8))))) 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 13)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 19))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot
                          (Nat.pow 57 17))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q146) 1 (@Tropic.checked q6 q14 _ 57 rfl rfl) q82 :) :); have q150 := (fun (q122 : Tropic.Cmp q6 q42 q10 q9) => Tropic.Step.cmp_link _ _ _ _ q122 q46
                          (Classical.byContradiction q148) :); have q151 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 7 q9 57 rfl rfl) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 57 7))) q151 (Tropic.Pack.spot (Nat.pow 57 10)) q77 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 3)) q121 _ q152 :);
                          (Tropic.Lin.finish q6 q14 true q10 true (Tropic.Pack.spot (Nat.pow 57 12)) (@Tropic.spot_intro _ _ 12 _ 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 57 7)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 9)) (Tropic.Pack.spot
                             (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot
                             (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.spot (Nat.pow 57 11)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.plus (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.spot (Nat.pow 57 10))))) (Tropic.Lin.plus _ _ _ _ _ q120 _ q153) 0 (@Tropic.checked q6 q14 _ 57 rfl rfl) q82 :)
                        exact Classical.byContradiction q155)) (by rw [Frame.Code.res_eq]; (set_option backward.isDefEq.respectTransparency false in
                                                                                            let q2 := x.val i
                                                                                            let q3 := |Scale.res G q2|
                                                                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                            let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                            let q7 := Scale.R.val (Scale.res G q2)
                                                                                            let q8 := |q7|
                                                                                            let q9 := Scale.R.val (Scale.res G c)
                                                                                            let q10 := Tropic.Op.sub q6 q8 q9
                                                                                            let q11 := q2 - q7
                                                                                            let q12 := Tropic.Op.neg q6 q7
                                                                                            let q13 := Tropic.Op.neg q6 q2
                                                                                            let q14 := Tropic.Op.sub q6 |q2| c
                                                                                            let q15 := Tropic.Step.one q6
                                                                                            let q16 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h =>
                                                                                                                               q7) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 q8 q12)) (Tropic.fork q6 5
                                                                                                                               (Tropic.fork q6 4 (fun h => q8) fun h => q10) (Tropic.fork q6 6 (fun h => q9) (Tropic.fork q6 7 (fun h => q13)
                                                                                                                               fun h => q2)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 |q2| q13)
                                                                                              fun h => |q2|) (Tropic.fork q6 11 (fun h => q14) fun h => c)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => q11) fun h => c - q9)
                                                                                              (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q8 q7) (Tropic.fork q6 16 (fun h => Tropic.Op.sub q6 |q2| q2) fun h => q15)))) }
                                                                                            have q17 := Tropic.spot_intro q6 q16 2 (Tropic.Step.zero q6) 31 rfl rfl
                                                                                            have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 0 q12 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 31 rfl rfl) _ _ q17
                                                                                              (Tropic.Op.negRow q6 q7)
                                                                                            have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q16 3 _ 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q12 31 rfl rfl) _ _
                                                                                              (Tropic.spot_intro q6 q16 4 q8 31 rfl rfl) (Tropic.Op.subRow q6 q8 q12)
                                                                                            have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                                                                            have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 7 q13 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 8 q2 31 rfl rfl) _ _ q17
                                                                                              (Tropic.Op.negRow q6 q2)
                                                                                            have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q10 _ (@Tropic.spot_intro q6 q16 5 q10 31 rfl rfl) q9 _
                                                                                              (@Tropic.spot_intro q6 q16 6 q9 31 rfl rfl) q8 _ (Tropic.spot_intro q6 q16 4 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 q9))) _ q21
                                                                                            have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 11 q14 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 12 c 31 rfl rfl) _ _
                                                                                              (Tropic.spot_intro q6 q16 10 (|q2|) 31 rfl rfl) (Tropic.Op.subRow q6 (|q2|) c)
                                                                                            have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 9 _ 31 rfl rfl) q13 _
                                                                                              (Tropic.spot_intro q6 q16 7 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 10 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ q13))) _ q23
                                                                                            have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.radd q6 q16 q11 _
                                                                                              (@Tropic.spot_intro q6 q16 13 q11 31 rfl rfl) q7 _ (Tropic.spot_intro q6 q16 1 q7 31 rfl rfl) q2 _ (Tropic.spot_intro q6 q16 8 q2 31 rfl rfl)
                                                                                              (@Tropic.Op.subRow q6 q2 q7)) _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 14 _ 31 rfl rfl) q9 _
                                                                                              (@Tropic.spot_intro q6 q16 6 q9 31 rfl rfl) c _ (Tropic.spot_intro q6 q16 12 c 31 rfl rfl) (@Tropic.Op.subRow q6 c q9)))
                                                                                            have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22) _ q25
                                                                                            let q28 := Tropic.Step.two q6
                                                                                            have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q10 _ (Tropic.spot_intro q6 q16 5 q10 31 rfl rfl) q9 _
                                                                                              (@Tropic.spot_intro q6 q16 6 q9 31 rfl rfl) q8 _ (Tropic.spot_intro q6 q16 4 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 q9))) _
                                                                                              (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 16 _ 31 rfl rfl) q2 _
                                                                                              (Tropic.spot_intro q6 q16 8 q2 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 10 (|q2|) 31 rfl rfl) (@Tropic.Op.subRow q6 _ q2)))
                                                                                            have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 15 _ 31 rfl rfl) q7 _
                                                                                              (Tropic.spot_intro q6 q16 1 q7 31 rfl rfl) q8 _ (Tropic.spot_intro q6 q16 4 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 q7)) _ q29
                                                                                            have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 14 (c - q9) 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 6 q9 31 rfl rfl) _ _
                                                                                              (Tropic.spot_intro q6 q16 12 c 31 rfl rfl) (Tropic.Op.subRow q6 c q9)
                                                                                            have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q11 _ (@Tropic.spot_intro q6 q16 13 q11 31 rfl rfl) q7 _
                                                                                              (Tropic.spot_intro q6 q16 1 q7 31 rfl rfl) q2 _ (Tropic.spot_intro q6 q16 8 q2 31 rfl rfl) (@Tropic.Op.subRow q6 q2 q7))) _ q31
                                                                                            have q33 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q32)
                                                                                            have q35 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q16 16 _ 31 rfl rfl) (Tropic.Op.maxX q6 q2 q13)
                                                                                            have q38 := @Iff.mp _ (Tropic.Good q6 true true q14) (Tropic.Op.leSub q6 (|q2|) c) (@Iff.mp _ _ (@Frame.Code.box_iff G κ C V F X x c) hx i e)
                                                                                            have q39 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q16 11 q14 31 rfl rfl) q38
                                                                                            let q42 := Scale.R.val q3
                                                                                            have q56 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q15 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                                                                                              (@Frame.Code.mod G κ C V F X x i))
                                                                                            have q77 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q16 9 _ 31 rfl rfl) (Tropic.Op.maxY q6 q2 q13)
                                                                                            have q87 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 31 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))))
                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) 31 rfl rfl
                                                                                            have q89 := fun (q1 : ¬q3 ≤ Scale.res G c) => have q45 := (fun (q41 : Tropic.Good q6 false false q10) => have q43 := (@Iff.mpr (q42 ≤ q9)
                                                                                              (Tropic.Good q6 true true q10) (Tropic.Op.leSub q6 q8 q9) (Tropic.Step.of_zero _ _ true q41) :); (q1 (Iff.mpr (@RTrop.le G q3
                                                                                              (Scale.res G c)) q43) :) :); have q52 := (fun (q48 : q42 = q9) => have q49 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                                                                                              (@Tropic.Op.eqSub q6 q8 q9) q48) :); have q50 := (@Iff.mpr (q42 ≤ q9) (Tropic.Good q6 true true q10) (Tropic.Op.leSub q6 q8 q9) q49 :); (q1
                                                                                              (Iff.mpr (@RTrop.le G q3 (Scale.res G c)) q50) :) :); have q53 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 (Scale.res G c)) (Iff.mpr
                                                                                              (@Iff.refl _) q52) :); have q55 := (fun (q47 : ¬Tropic.Cmp q6 (Scale.v G) q15 q10) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q42 - q9))
                                                                                              (@Iff.refl _) q53 (@Iff.mpr _ _ (@Iff.refl _) q47) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 17 q15 31 rfl rfl) _ _
                                                                                              (Tropic.spot_intro q6 q16 5 q10 31 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Mag.rootMark q6
                                                                                              (Scale.v G)) :); have q60 := (fun (q40 : Tropic.Promo q6 false q10 q11) => have q46 := (Tropic.Step.cmp_link _ q28 _ _
                                                                                              (Tropic.Step.promo_cmp _ _ _ _ q40) q45 :); have q58 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q16 5 q10 31 rfl rfl) _ _
                                                                                              (Tropic.spot_intro q6 q16 13 q11 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q40) q45 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                                                              have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 13 q11 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 17 q15 31 rfl rfl)
                                                                                              (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (@Frame.Code.mod G κ C V F X x i))) q46 _
                                                                                              (Tropic.Mag.plus _ _ _ _ q57 _ q58) (@Tropic.checked q6 q16 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :);
                                                                                              have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 13 q11 31 rfl rfl) q60 :); have q65 := (fun
                                                                                              (q62 : Tropic.Promo q6 true q10 (c - q9)) => have q63 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q62) q45 :);
                                                                                              have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 14 (c - q9) 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 17 q15 31 rfl rfl)
                                                                                              (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G c) mc)) q63 _ (@Tropic.Mag.plus q6 q16 _ _ q57 _
                                                                                              (@Tropic.Mag.weak q6 q16 _ q28 q10 _ (Tropic.spot_intro q6 q16 5 q10 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 14 (c - q9) 31 rfl rfl)
                                                                                              (Tropic.Step.promo_cmp _ _ _ _ q62) q45 (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q16 _ 31 rfl rfl) :);
                                                                                              (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 14 (c - q9) 31 rfl rfl) q65 :);
                                                                                              have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 13)) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q66 :);
                                                                                              have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q39 _ q67 :); have q71 := (fun
                                                                                              (q69 : Tropic.Good q6 true true q10) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 (Scale.res G c)) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q8 q9) q69)) :);
                                                                                              have q73 := (fun (q27 : ¬Tropic.Cmp q6 q28 q10 (Tropic.Op.sub q6 q8 q7)) => have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                              (@Tropic.spot_intro q6 q16 15 _ 31 rfl rfl) q27 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q34
                                                                                              (Tropic.Pack.spot (Nat.pow 31 16)) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q33) _ q36 :);
                                                                                              (Tropic.Lin.finish q6 q16 true q10 true (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q6 q16 5 q10 31 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot
                                                                                              (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 31 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                              (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))))) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.spot (Nat.pow 31 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 31 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))))
                                                                                              (Tropic.Lin.plus _ _ _ _ _ q37 _ q68) 0 (@Tropic.checked q6 q16 _ 31 rfl rfl) q71 :) :); have q74 := (Tropic.Step.cmp_link _ _ _ _
                                                                                              (Classical.byContradiction q73) q45 :); have q75 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q8 q12) true (Tropic.Op.maxComp q6 q7 q12 q74) :);
                                                                                              have q76 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q16 3 _ 31 rfl rfl) q75 :); have q78 := (Tropic.Lin.plus _ _ _ _
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q76 (Tropic.Pack.spot (Nat.pow 31 9)) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _
                                                                                              (Tropic.Lin.ofZero _ _ true q10 _ q26) _ q78 :); have q84 := (fun (q4 : ¬Tropic.Promo q6 true q10 q11) =>
                                                                                              have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 13 q11 31 rfl rfl) q4 :); have q81 := (Tropic.Lin.plus _ _ _ _
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q66 :);
                                                                                              have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q39 _ q81 :); (Tropic.Lin.finish q6 q16 true q10 true
                                                                                              (Tropic.Pack.spot (Nat.pow 31 5)) (@Tropic.spot_intro q6 _ 5 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot
                                                                                              (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                                                                                              (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9))
                                                                                              (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                              (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 31 12))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q82) 0 (@Tropic.checked q6 q16 _ 31 rfl rfl) q71 :) :);
                                                                                              have q85 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84) :); have q86 := (Tropic.Mag.weak _ _ _ q28 _ _
                                                                                              (Tropic.spot_intro q6 q16 5 q10 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 13 q11 31 rfl rfl) q85 q45 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                                                              have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 13 q11 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 17 q15 31 rfl rfl) q56
                                                                                              (Tropic.Step.cmp_link _ q28 _ _ q85 q45) _ (Tropic.Mag.plus _ _ _ _ q57 _ q86) q87 :); (Tropic.Mag.finish _ _ q88 :)
                                                                                            exact Classical.byContradiction q89))
    (abs_nonneg _) (abs_nonneg _)

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
