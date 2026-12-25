-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cutting
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.ShaFiniteness.FS.Menu

/-!
# Section strips in a cutting

We work at variable internal widths, not just standard widths: powers and
shift operators need only realize their costs up to infinitesimal error.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


structure Strip (u : Cutting) (x : ℝˢ) where
  width : u.z.Width x
  bdd : x ≼ 1
  B : u.W.Bundle
  link : u.rc.Link (u.z.sec x) B

variable {u : Cutting} {x : ℝˢ}

namespace Strip

theorem exists_of (u : Cutting) (h : 0 ≤ x) (b : x ≼ 1) : Nonempty (Strip u x) := by
  have hx : u.z.Width x := ⟨h, by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := (Play.z u.toPlay).toParams
                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                   let q6 := ScaleSeq.Slack 600000000
                                   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@ScaleSeq.Slack_growth _))
                                     (Tropic.Step.of_zero q5 q6 true q3)
                                   have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.G) q6 (Tropic.Step.one q5) (@And.right _ _ (@ScaleSeq.SlackS_cmp _)) q8
                                   have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => x }) 0 (Tropic.Step.one q5) 5 rfl rfl
                                   have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => x }) 1 x 5 rfl rfl
                                   have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => x }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                   have q16 := fun (q1 : ¬Scale.Mod (Params.d q2) x) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v (Params.d q2)) x (Tropic.Step.one q5) q1 :); have q13 := (Tropic.Mag.weak _ _ _
                                     (Tropic.Step.two q5) _ _ q11 _ _ q10 b q12 (Tropic.Mag.twoMark q5 (Scale.v (Params.d q2))) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
                                   exact Classical.byContradiction q16)⟩
  have f : RC.Fits (u.z.sec x) :=
    ⟨by rw [u.z.dim_V hx]; (set_option backward.isDefEq.respectTransparency false in
                            let q2 := (Play.z u.toPlay).toSettings
                            let q3 := q2.G
                            have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q5 := Scale.res q3 x
                            have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                            let q9 := Scale.v q3
                            let q10 := Tropic.Step.one q8
                            have q11 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
                            have q12 := @Iff.mp _ (¬Tropic.Cmp q8 (ScaleSeq.Q 200000000) (ScaleSeq.Q 300000000) q10) (@Iff.refl _) (ScaleSeq.Q_gap q11)
                            have q13 := Tropic.Step.cmp_link q8 q2.bar (ScaleSeq.Q 300000000) q10 (@And.right _ _ (@ScaleSeq.QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
                            let q14 := Scale.R.val q5
                            let q15 := x - q14
                            have q16 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q14) fun h => x) }) 1 q10 7 rfl rfl
                            have q17 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q14) fun h => x) }) 3 x 7 rfl rfl
                            let q18 := Tropic.Step.two q8
                            have q20 := Tropic.checked q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q14) fun h => x) }) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                            have q22 := fun (q6 : ¬Tropic.Cmp q8 q9 x q10) => have q19 := (Tropic.Mag.weak _ _ _ q18 _ _ q17 _ _ q16 b (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q8 q9) :);
                              have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q17 q6 q13 _ q19 q20 :); (Tropic.Mag.finish _ _ q21 :)
                            have q23 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q22)
                            have q24 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q15) (@Iff.refl _) q23
                            have q26 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ q15 _ (@Tropic.spot_intro q8 _ 0 q15 7 rfl rfl) q14 _ (@Tropic.spot_intro q8 _ 2 q14 7 rfl rfl) x _ q17
                              (@Tropic.Op.subRow q8 x q14)))
                            have q35 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q14) fun h => x) }) 0 q15 7 rfl rfl
                            have q41 := fun (q1 : ¬Grow 2 q5 1) => have q29 := (fun (q28 : Tropic.Cmp q8 2 q14 q10) => q1 (@Iff.mpr _ _ (@RTrop.grow q3 _ q5 _) q28) :); have q34 := (fun (q27 : Tropic.Cmp q8 q18 q14 x) =>
                              have q30 := (Tropic.Step.cmp_link _ _ _ _ q27 (Tropic.Step.cmp_z _ _ _ _ q29) :); have q31 := (Tropic.Mag.weak _ _ _ q18 _ _ q17 _ _ q16 b q30 (Tropic.Mag.twoMark q8 2) :);
                              have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 2 q14 7 rfl rfl) _ _ q17 q27 (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q8 2) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _
                              (@Tropic.spot_intro q8 _ 2 q14 7 rfl rfl) q29 q13 _ (Tropic.Mag.plus _ _ _ _ q31 _ q32) (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :) :); have q38 := (fun
                              (q25 : ¬Tropic.Cmp q8 q18 q14 q15) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q17 q34) (Tropic.Pack.spot (Nat.pow 7 0))
                              (Tropic.Lin.ofSmall _ _ false _ false _ _ q35 q25) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q8 _ 2 q14 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q26 _ q36) 0 (@Tropic.checked q8 _ _ 7 rfl rfl)
                              (Tropic.Step.cmp_z _ _ _ _ q29) :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q29) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q24 q39 _ (@Tropic.Mag.plus q8 _ q9 _ (@Tropic.Mag.strong q8 _ q9 _ q10 _ q16 q14 _
                              (@Tropic.spot_intro q8 _ 2 q14 7 rfl rfl) q29 q13) _ (@Tropic.Mag.weak q8 _ q9 q18 q14 _ (@Tropic.spot_intro q8 _ 2 q14 7 rfl rfl) q15 _ q35 (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q29)
                              (Tropic.Mag.twoMark q8 q9))) (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :)
                            exact Classical.byContradiction q41), by rw [u.z.sec_vol]; (set_option backward.isDefEq.respectTransparency false in
                                                                                        let q2 := (Play.z u.toPlay).G
                                                                                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                        have q4 := @Scale.instIsStrictOrderedRingR q2
                                                                                        let q5 : Tropic.Kit := { K := Scale.R q2, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                                                                        have q7 := fun (q1 : @Not (@Grow (Scale.R q2) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q5) (Tropic.Step.zero q5) (Tropic.Step.one q5) q1 rfl
                                                                                        exact Classical.byContradiction q7),
     ⟨0, by (set_option backward.isDefEq.respectTransparency false in
             let q2 := (Play.z u.toPlay).G
             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             have q4 := @Scale.instIsStrictOrderedRingR q2
             let q5 : Tropic.Kit := { K := Scale.R q2, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
             have q7 := fun (q1 : @Not (@Grow (Scale.R q2) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q5) (Tropic.Step.zero q5) (Tropic.Step.one q5) q1 rfl
             exact Classical.byContradiction q7), fun X => .of_le (u.z.sec_upper X)⟩⟩
  obtain ⟨B,⟨l⟩⟩ := u.rc.has _ f
  exact ⟨⟨hx,b,B,l⟩⟩

variable (X : Strip u x)

theorem vol : HasSt x X.B.obj.vol := by
  have h := X.link.cold.st_vol
  rw [u.z.dim_V X.width] at h
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 := Stage.Obj.vol X.B.obj
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q6 := (Dock.station u.dock).toSettings
   let q7 := q6.G
   let q8 := Scale.v q7
   let q9 := Tropic.Step.one q5
   let q11 := x - Scale.R.val (Scale.res q7 x)
   let q13 := Tropic.Step.two q5
   let q14 := x - EmbedStd.up q3
   have q15 := @Scale.instIsStrictOrderedRingR q7
   let q16 := Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x) - Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)
   have q17 := Tropic.spot_intro q5 ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11)
                                         (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16)
     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8)
     (fun (h : ℕ) => Tropic.Op.sub q5 (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) 3 q14 21 rfl rfl
   have q18 := Tropic.spot_intro q5 ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11)
                                         (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16)
     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8)
     (fun (h : ℕ) => Tropic.Op.sub q5 (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) 4 (EmbedStd.up q3) 21 rfl rfl
   have q19 := Tropic.spot_intro q5 ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11)
                                         (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16)
     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8)
     (fun (h : ℕ) => Tropic.Op.sub q5 (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) 1 x 21 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 (Tropic.Op.subRow q5 x (EmbedStd.up q3))
   have q21 := Tropic.spot_intro q5 ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11)
                                         (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16)
     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8)
     (fun (h : ℕ) => Tropic.Op.sub q5 (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) 5 q16 21 rfl rfl
   have q22 := Tropic.spot_intro q5 ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11)
                                         (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16)
     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8)
     (fun (h : ℕ) => Tropic.Op.sub q5 (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) 6 (Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) 21 rfl rfl
   have q23 := Tropic.spot_intro q5 ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11)
                                         (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16)
     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8)
     (fun (h : ℕ) => Tropic.Op.sub q5 (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) 7 (Scale.R.val (Scale.res (Play.z u.toPlay).G x)) 21 rfl rfl
   have q24 := Tropic.Op.subRow q5 (Scale.R.val (Scale.res (Play.z u.toPlay).G x)) (Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3))
   have q25 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q23 q24)
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q11 _ (@Tropic.spot_intro q5 _ 2 q11 21 rfl rfl) _ _ q23 x _ q19 (@Tropic.Op.subRow q5 x _))) _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _
     (@Tropic.spot_intro q5 _ 10 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 9 _ 21 rfl rfl) _ _ q22 (@Tropic.Op.subRow q5 _ _)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 9 _ 21 rfl rfl) _ _ q18 (@Tropic.Op.subRow q5 _ _)) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q25) _ q27
   have q32 := fun (q30 : Tropic.Cmp q5 2 q9 q16) => Iff.mp (@Iff.refl _) h (@Iff.mpr _ _ (@RTrop.grow q7 _ _ _) q30)
   have q35 := ScaleSeq.Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
   have q36 := @Iff.mp _ (¬Tropic.Cmp q5 (ScaleSeq.Ej 0) (ScaleSeq.Ej 54) q9) (@Iff.refl _) q35
   have q37 := Tropic.Step.cmp_link q5 (Scale.v q6.sharp) (ScaleSeq.Ej 54) q9 (@And.right _ _ (@ScaleSeq.EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q36)
   have q39 := Tropic.spot_intro q5 ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11)
                                         (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16)
     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8)
     (fun (h : ℕ) => Tropic.Op.sub q5 (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) 0 q9 21 rfl rfl
   have q42 := Tropic.checked q5 ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11)
                                      (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16)
     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8)
     (fun (h : ℕ) => Tropic.Op.sub q5 (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))) 21 rfl rfl
   have q46 := Tropic.spot_intro q5 ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11)
                                         (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16)
     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8)
     (fun (h : ℕ) => Tropic.Op.sub q5 (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) 10 (Tropic.Op.sub q5 (Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)) 21 rfl rfl
   have q47 := @Iff.mp (Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3) = Scale.R.val (Scale.ofReal q7 q3)) (Tropic.Good q5 false false (Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3))) (@Tropic.Op.eqSub q5 _ _) (@Iff.mp _ _ (@RTrop.eq q7 _ _) (@EmbedStd.residue q7 q3))
   have q48 := Tropic.spot_intro q5 ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11)
                                         (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16)
     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8)
     (fun (h : ℕ) => Tropic.Op.sub q5 (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) 2 q11 21 rfl rfl
   have q50 := Tropic.spot_intro q5 ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11)
                                         (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16)
     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8)
     (fun (h : ℕ) => Tropic.Op.sub q5 (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) 8 (Tropic.Op.sub q5 (EmbedStd.up q3) (std q3)) 21 rfl rfl
   have q51 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (EmbedStd.up q3) (std q3))) (@Tropic.Op.eqSub q5 _ _) (EmbedStd.hyper q3)
   have q61 := fun (q1 : ¬HasSt x q3) => have q34 := (fun (q33 : ¬Tropic.Cmp q5 q13 q9 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q37 :);
     have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ q17 (Classical.byContradiction q34) q37 (Tropic.Mag.twoMark q5 2) :); have q44 := (fun (q29 : Tropic.Cmp q5 q13 q14 q16) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q21 q29 q38
     (Tropic.Mag.twoMark q5 2) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q39 q32 (Tropic.Step.cmp_link _ _ _ _ q29 q38) _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) q42 :); (Tropic.Mag.finish _ _ q43 :) :);
     have q45 := (Tropic.Lin.plus q5 ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11)
                                          (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16)
     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7) (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8)
     (fun (h : ℕ) => Tropic.Op.sub q5 (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) false q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10))
     (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))))) (Tropic.Lin.ofZero _ _ false q14 _ q28) (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q21 q44) :);
     have q54 := (fun (q12 : ¬Tropic.Cmp q5 q13 q14 q11) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q48 q12) (Tropic.Pack.spot (Nat.pow 21 10))
     (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q46 q47) :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Lin.ofGood _ _ false q14 true _ _ q50 q51) _ q49 :); (Tropic.Lin.finish q5
     ({ base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => x) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q11) (Tropic.fork q5 (nat_lit 3) (fun
          (h : ℕ) => q14) fun (h : ℕ) => @EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3))) (Tropic.fork q5 (nat_lit 7) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q16) (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) fun (h : ℕ) => Scale.R.val (G := q7) (Scale.res (Play.z u.toPlay).G x))) (Tropic.fork q5 (nat_lit 8) (fun (h : ℕ) => Tropic.Op.sub q5
     (@EmbedStd.up _ instFieldHy instLinearOrderHy q2 _ q3) (std q3)) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => std q3) fun (h : ℕ) => Tropic.Op.sub q5 (Scale.R.val (G := q7)
     (@EmbedStd.up _ Scale.instFieldR Scale.instLinearOrderR q15 _ q3)) (std q3)))) }) false q14 false (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q5 _ 3 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot
     (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))))
     (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q52) 0
     (@Tropic.checked q5 _ _ 21 rfl rfl) q38 :) :); have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q38 :); have q57 := (fun (q10 : ¬Tropic.Cmp q5 q8 q9 q11) => have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 2 q11 21 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 0 q9 21 rfl rfl) q10 q55 _ (@Tropic.Mag.plus q5 _ q8 _ (@Tropic.Mag.weak q5 _ q8 q13 q9 _ q39 q14 _ q17 (Classical.byContradiction q34) q37
     (@Tropic.Mag.twoMark q5 q8)) _ (@Tropic.Mag.weak q5 _ q8 q13 q14 _ q17 q11 _ q48 (Classical.byContradiction q54) q38 (@Tropic.Mag.twoMark q5 q8))) (@Tropic.checked q5 _ _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :) :);
     have q59 := (fun (q4 : Tropic.Cmp q5 q8 x q9) => @Iff.mp _ (¬Tropic.Cmp q5 q8 q9 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q7 x) q4) (Classical.byContradiction q57) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 x 21 rfl rfl) q59 q37 _ (@Tropic.Mag.weak q5 _ q8 q13 x _ q19 q9 _ q39 (@bdd u x X) (@Tropic.Step.cmp_z q5 q8 x q9 q59) (@Tropic.Mag.twoMark q5 q8))
     (@Tropic.checked q5 _ _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :)
   exact Classical.byContradiction q61)

theorem semistable : X.B.Semistable :=
  X.link.semistable (fun U => .of_le (u.z.sec_upper U)) (by rw [u.z.sec_vol]; (set_option backward.isDefEq.respectTransparency false in
                                                                               let q2 := (Dock.station u.dock).G
                                                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                               have q4 := @Scale.instIsStrictOrderedRingR q2
                                                                               let q5 : Tropic.Kit := { K := Scale.R q2, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                                                               let q6 : (Scale.R q2) := max (0 - 0) 0
                                                                               let q7 := Tropic.Op.sub q5 q6 (Tropic.Step.zero q5)
                                                                               let q8 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q5) (Tropic.fork q5 2 (fun h =>
                                                                                 Tropic.Op.sub q5 q6 (0 - 0)) (Tropic.fork q5 3 (fun h => q6) fun h => q7)) }
                                                                               have q9 := Tropic.spot_intro q5 q8 2 (Tropic.Op.sub q5 q6 (0 - 0)) 13 rfl rfl
                                                                               have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q5 q8 0 (0 - 0) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 3 q6 13 rfl rfl) (Tropic.Op.subRow q5 q6
                                                                                 (0 - 0))
                                                                               have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q8 q7 _ (@Tropic.spot_intro q5 q8 4 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 1 _ 13 rfl rfl) q6 _
                                                                                 (Tropic.spot_intro q5 q8 3 q6 13 rfl rfl) (@Tropic.Op.subRow q5 q6 _))
                                                                               have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _
                                                                                 (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                                                               let q15 := Tropic.Step.two q5
                                                                               have q17 := Tropic.Lin.ofGood _ _ false q6 false _ _ (@Tropic.spot_intro q5 q8 1 _ 13 rfl rfl) rfl
                                                                               let q21 := Tropic.Step.one q5
                                                                               have q25 := fun (q23 : Tropic.Good q5 false false q21) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q23)
                                                                               have q32 := Tropic.spot_intro q5 q8 1 (Tropic.Step.zero q5) 13 rfl rfl
                                                                               have q33 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R q2) (Tropic.Step.zero q5))
                                                                               have q41 := fun (q1 : @Not (@AlmostLE (Scale.R q2) _ _ 2 0 0)) => have q22 := (fun (q20 : ¬Tropic.Cmp q5 q15 q21 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                                                                 have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q25 :); have q28 := (fun (q14 : ¬Tropic.Cmp q5 q15 q6 q7) =>
                                                                                 have q16 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q8 4 q7 13 rfl rfl) q14 :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                 (Nat.pow 13 1)) q17 (Tropic.Pack.spot (Nat.pow 13 4)) q16 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q8 _ q6 _ q11) _ q18 :);
                                                                                 (Tropic.Lin.finish q5 q8 false q6 false (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q5 q8 3 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 4)))) q19 0 (@Tropic.checked q5 q8 _ 13 rfl rfl) q26 :) :); have q30 := (fun
                                                                                 (q13 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q6 (0 - 0))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q26
                                                                                 (@Tropic.Op.maxComp q5 _ _ q13) :); have q31 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q30) :); have q34 := (Tropic.Lin.plus _ _ _ _
                                                                                 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q32 q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))
                                                                                 (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q31) :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q12) _ q34 :); have q39 := (fun
                                                                                 (q36 : Tropic.Good q5 true true q7) => have q37 := (Tropic.Step.sign_zero _ q7 (@Tropic.Op.maxY q5 _ _) q36 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                 (Classical.byContradiction q28) q26 q37 :) :); (Tropic.Lin.finish q5 q8 true q7 true (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl)
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 13 2))))) q35 0 (@Tropic.checked q5 q8 _ 13 rfl rfl) q39 :)
                                                                               exact Classical.byContradiction q41))

def ev (s : Stamp) : X.B.obj ⟶ₒ (u.plate s).obj :=
  X.link.cold.map (u.tile s).cold (u.z.ev (lip s) x)

def ey (s : Stamp) (v : FinPlace u.d.K) :
    X.B.loc v ⟶ₜ (u.plate s).loc v :=
  (X.link.hot v).map ((u.tile s).hot v) (u.z.ey (lip s) (std v.1) x)

theorem sync (s w v) : X.B.Sync ((u.plate s).can w) (X.ev s) v (X.ey s v) := by
  have h : X.B.Sync ((u.tile s).can w) (X.ev s) v (X.ey s v) :=
    X.link.sync ((u.tile s).link w) v
      (u.z.slot_spec_ev (u.lip_live s) (u.has v.1) X.width (std w))
  exact WC.Bundle.Sync.recoat (A := X.B) (B := (u.tile s).can w) (a := X.B.coat) (b := (u.plate s).coat w) h
    (X.B.spec_id v).sync ((u.wrap s).dress.inv w v).sync

theorem res_ev {s t} (h : t ≤ s) : (u.res s t).comp (X.ev s) = X.ev t := by
  change ((u.tile s).cold.map (u.tile t).cold _).comp
    (X.link.cold.map (u.tile s).cold (u.z.ev _ _)) = _
  rw [← RC.Cold.Link.map_comp, u.z.res_ev (u.lip_live s) (lip_mono h) X.width]
  rfl

theorem ev_inj (s : Stamp) (h : x ≤ std s.width) :
    Function.Injective (X.ev s) :=
  X.link.cold.injective (u.tile s).cold
    (u.z.ev_inj (u.lip_live s) X.width (by rw [Play.lip_mu]; exact .of_le h))

theorem ev_surj (s : Stamp) (h : std s.width ≤ x) :
    Function.Surjective (X.ev s) :=
  X.link.cold.surjective (u.tile s).cold
    (u.z.ev_surj (u.lip_live s) X.width (by rw [Play.lip_mu]; exact .of_le h))

theorem faithful : ∃ s : Stamp, Function.Injective (X.ev s) := by
  obtain ⟨r,h⟩ := bdd_by_real X.bdd
  obtain ⟨n, hn⟩ := exists_nat_gt r
  refine ⟨Stamp.long n, X.ev_inj _ ((le_abs_self _).trans (h.trans ?_))⟩
  rw [Stamp.long_width]
  change std r ≤ (std (n + 1 : ℝ) : ℝˢ)
  (suffices q0 : r ≤ Nat.cast n + 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std r) _ (fun i => r) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ r)
      have q3 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast n + 1)
      have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Nat.cast n + 1)) _ (fun i => Nat.cast n + 1) q2 q3
      have q5 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q4
      exact Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0)))
  linarith

set_option maxHeartbeats 4000000 in
theorem integral {w : ℝ} (s : Stamp) (h : x ≤ std w) :
    X.B.Integral ((u.plate s).can w) (X.ev s) := by
  have k (t : Stamp) : X.B.Integral ((u.old t).can w) (X.ev t) := by
    have q := u.z.slot_ev (u.lip_mod t) X.width (y := std w) (by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q2 := (Play.z u.toPlay).toSettings
                                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                  let q6 := ScaleSeq.Slack 600000000
                                                                  have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                                    (@ScaleSeq.Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                                  have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.G) q6 (Tropic.Step.one q5) (@And.right _ _ (@ScaleSeq.SlackS_cmp _)) q8
                                                                  have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) 0 (Tropic.Step.one q5) 5 rfl rfl
                                                                  have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) 1 (std w) 5 rfl rfl
                                                                  have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 5 1))))) 5 rfl rfl
                                                                  have q16 := fun (q1 : ¬Scale.Mod q2.u (std w)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v q2.u) (std w) (Tropic.Step.one q5) q1 :); have q13 := (Tropic.Mag.weak _ _ _
                                                                    (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left (trop_std w)) q12 (Tropic.Mag.twoMark q5 (Scale.v q2.u)) :);
                                                                    have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
                                                                  exact Classical.byContradiction q16)) (.of_le h)
    exact X.link.integral ((u.tile t).link w) (u.z.ev (lip t) x) (by (set_option backward.isDefEq.respectTransparency false in
                                                                      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                      let qq3 := Play.z u.toPlay
                                                                      let qq4 := qq3.toPlates
                                                                      let qq5 := Curve.Bundle.pole (Station.sec qq3 x) (Station.slot qq3 (lip t) (std w) Swatch.canon) (Plates.ev qq4 (lip t) x)
                                                                      let qq7 := qq5 - 0
                                                                      have qq9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let qq10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq9 }
                                                                      let qq11 := Tropic.Step.one qq10
                                                                      have qq13 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
                                                                      have qq14 := @Iff.mp _ (¬Tropic.Cmp qq10 (ScaleSeq.Q 200000000) (ScaleSeq.Q 300000000) qq11) (@Iff.refl _) (ScaleSeq.Q_gap qq13)
                                                                      let qq15 := qq4.toSettings
                                                                      have qq16 := Tropic.Step.cmp_link qq10 qq15.bar (ScaleSeq.Q 300000000) qq11 (@And.right _ _ (@ScaleSeq.QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq14)
                                                                      let qq17 := Tropic.Step.cost qq10 2
                                                                      have qq18 := Tropic.spot_intro qq10 (@Tropic.Basis.mk qq10 (nat_lit 7) (@Tropic.fork qq10 (nat_lit 1) (Tropic.fork qq10 0 (fun h => qq17) fun h => qq11)
                                                                        (@Tropic.fork qq10 (nat_lit 2) (fun h => 2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq7) (@Scale.R.val
                                                                        ((Dock.station u.dock).G) 0))))) 1 qq11 7 rfl rfl
                                                                      have qq19 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq18)
                                                                      let qq21 := Tropic.Step.two qq10
                                                                      have qq24 := fun (qq22 : Tropic.Good qq10 false false qq17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq22)
                                                                      have qq25 := Tropic.spot_intro qq10 (@Tropic.Basis.mk qq10 (nat_lit 7) (@Tropic.fork qq10 (nat_lit 1) (Tropic.fork qq10 0 (fun h => qq17) fun h => qq11)
                                                                        (@Tropic.fork qq10 (nat_lit 2) (fun h => 2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq7) (@Scale.R.val
                                                                        ((Dock.station u.dock).G) 0))))) 0 qq17 7 rfl rfl
                                                                      have qq27 := Tropic.Mag.ofUnit qq10 (@Tropic.Basis.mk qq10 (nat_lit 7) (@Tropic.fork qq10 (nat_lit 1) (Tropic.fork qq10 0 (fun h => qq17) fun h => qq11)
                                                                        (@Tropic.fork qq10 (nat_lit 2) (fun h => 2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq7) (@Scale.R.val ((Dock.station u.dock).G) 0)))))
                                                                        (Scale.v qq15.u) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq19
                                                                      have qq32 := Tropic.spot_intro qq10 (@Tropic.Basis.mk qq10 (nat_lit 7) (@Tropic.fork qq10 (nat_lit 1) (Tropic.fork qq10 0 (fun h => qq17) fun h => qq11)
                                                                        (@Tropic.fork qq10 (nat_lit 2) (fun h => 2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq7) (@Scale.R.val
                                                                        ((Dock.station u.dock).G) 0))))) 2 2 7 rfl rfl
                                                                      have qq35 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale qq10 _ _ _ qq32 qq11 _ qq18 1 2 (@Tropic.Op.castRow qq10 2))
                                                                      have qq36 := Tropic.Lin.ofZero qq10 (@Tropic.Basis.mk qq10 (nat_lit 7) (@Tropic.fork qq10 (nat_lit 1) (Tropic.fork qq10 0 (fun h => qq17) fun h => qq11)
                                                                        (@Tropic.fork qq10 (nat_lit 2) (fun h => 2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq7) (@Scale.R.val ((Dock.station u.dock).G) 0))))) true 2
                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                        (Nat.pow 7 1)) 2)))) qq35
                                                                      have qq38 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq10 2)
                                                                      have qq40 := fun (qq34 : ¬Tropic.Cmp qq10 qq21 2 qq11) => have qq37 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                                                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ qq18 qq34) 2 :);
                                                                        (Tropic.Lin.finish _ _ _ _ true _ qq32 _ (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq37) 0 (@Tropic.checked qq10 _ _ 7 rfl rfl) qq38 :)
                                                                      have qq43 := fun (qq41 : Tropic.Good qq10 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq10 2) (Tropic.Step.of_zero _ _ true qq41)
                                                                      have qq44 := Tropic.Mag.weak _ _ _ _ _ _ qq32 _ _ qq18 (Classical.byContradiction qq40) qq43 (Tropic.Mag.twoMark qq10 (Scale.v qq15.u))
                                                                      have qq47 := Tropic.spot_intro qq10 (@Tropic.Basis.mk qq10 (nat_lit 7) (@Tropic.fork qq10 (nat_lit 1) (Tropic.fork qq10 0 (fun h => qq17) fun h => qq11)
                                                                        (@Tropic.fork qq10 (nat_lit 2) (fun h => 2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq7) (@Scale.R.val ((Dock.station u.dock).G) 0))))) 3 (@max
                                                                        (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq7) (@Scale.R.val ((Dock.station u.dock).G) 0)) 7 rfl rfl
                                                                      have qq49 := @Iff.mp _ (@Not (@Tropic.Cmp qq10 (Scale.v qq15.u) qq11 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq7) (@Scale.R.val ((Dock.station u.dock).G) 0))))
                                                                        (@Iff.refl _) (@Curve.Bundle.Budget.pole _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q)
                                                                      have qq50 := Tropic.checked qq10 (@Tropic.Basis.mk qq10 (nat_lit 7) (@Tropic.fork qq10 (nat_lit 1) (Tropic.fork qq10 0 (fun h => qq17) fun h => qq11) (@Tropic.fork qq10
                                                                        (nat_lit 2) (fun h => 2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq7) (@Scale.R.val ((Dock.station u.dock).G) 0))))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                      have qq52 := fun (qq1 : ¬AlmostLE 2 qq5 0) => have qq8 := (fun (qq6 : ¬Grow 2 1 (max qq7 0)) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq6) :); have qq12 := (@Iff.mp _
                                                                        (@Tropic.Cmp qq10 2 qq11 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq7) (@Scale.R.val ((Dock.station u.dock).G) 0))) (@RTrop.grow _ _ _ _)
                                                                        (Classical.byContradiction qq8) :); have qq31 := (fun (qq20 : Tropic.Cmp qq10 qq21 qq17 qq11) => have qq26 := (Tropic.Mag.weak _ _ _ _ _ _ qq25 _ _ qq18 qq20 qq24
                                                                        (Tropic.Mag.twoMark qq10 (Scale.v qq15.u)) :); have qq28 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq10 _ 0 qq17 7 rfl rfl) _
                                                                        (Tropic.Mag.plus _ _ _ _ qq27 _ qq26) (@Tropic.checked qq10 _ _ 7 rfl rfl) :); have qq29 := (Tropic.Mag.weak _ _ _ _ _ _ qq18 _ _
                                                                        (@Tropic.spot_intro qq10 _ 3 _ 7 rfl rfl) qq12 qq16 qq28 :); have qq30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq10 _ 3 _ 7 rfl rfl) _ _ qq18
                                                                        (@Iff.mp _ _ (@Iff.refl _) (@Curve.Bundle.Budget.pole _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q)) (Tropic.Step.cmp_link _ _ _ _ qq12 qq16) _ qq29
                                                                        (@Tropic.checked qq10 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq30 :) :); have qq33 := (Tropic.Mag.weak _ _ _ qq21 _ _ qq25 _ _ qq32
                                                                        (Tropic.Step.cost_ub _ _ qq31) qq24 (Tropic.Mag.twoMark qq10 (Scale.v qq15.u)) :); have qq45 := (Tropic.Mag.plus _ _ _ _ qq33 _ qq44 :);
                                                                        have qq46 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq10 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq27 _ qq45) (@Tropic.checked qq10 _ _ 7 rfl rfl) :);
                                                                        have qq48 := (Tropic.Mag.weak _ _ _ _ _ _ qq18 _ _ qq47 qq12 qq16 qq46 :); have qq51 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq47 _ _ qq18 qq49
                                                                        (Tropic.Step.cmp_link _ _ _ _ qq12 qq16) _ qq48 qq50 :); (Tropic.Mag.finish _ _ qq51 :)
                                                                      exact Classical.byContradiction qq52))
  rw [← X.res_ev (u.wrap s).le]
  exact ((u.wrap s).dress.integral w).comp (k _)

end Strip

def screen (w : ℝ) : ℝˢ := std (max w 0)

theorem st_screen {w : ℝ} (hw : 0 ≤ w) : HasSt (screen w) w := by
  rw [screen, max_eq_left hw]
  exact .of_std w

namespace Cutting
variable (u : Cutting)

def band (w) : Strip u (screen w) :=
  Classical.choice (Strip.exists_of u
    (by rw [screen]; (suffices q0 : 0 ≤ max w 0 from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                         have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                         have q3 := @Transfer.tr_std ShelfModel.Stage.first ℝ (max w 0)
                         have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (max w 0)) _ (fun i => max w 0) q2 q3
                         have q5 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q4
                         exact Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0))); exact le_max_right ..)
    (by rw [screen]; (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have q3 := fun (q1 : ¬Grow 2 (std (max w 0)) 1) => q1 (@And.left _ _ (@trop_std _))
                      exact Classical.byContradiction q3)))

theorem vol (w) : (u.band w).B.obj.vol = max w 0 :=
  (u.band w).vol.unique (HasSt.of_std _)

theorem gone {w} (hw : w ≤ 0) (x : (u.band w).B.obj) : x = 0 := by
  have e : (⊤ : (u.band w).B.obj.Cut) = ⊥ :=
    len_eq_zero.mp ((u.vol w).trans (max_eq_right hw))
  exact show x ∈ (⊥ : (u.band w).B.obj.Cut) from e ▸ Stage.Obj.Cut.mem_top

theorem vanish {w} (hw : w ≤ 0) (s) : (u.band w).ev s = 0 := by
  ext x; rw [u.gone hw x,map_zero,map_zero]

theorem ev_integral (s w) :
    (u.band w).B.Integral ((u.plate s).can w) ((u.band w).ev s) := by
  rcases le_total 0 w with h|h
  · exact (u.band w).integral s (by rw [screen,max_eq_left h])
  · rw [u.vanish h]
    exact WC.Bundle.integral_zero ..

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
