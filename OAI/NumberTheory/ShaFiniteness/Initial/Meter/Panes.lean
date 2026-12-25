-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Meter.Shade
public import OAI.NumberTheory.ShaFiniteness.Initial.Meter.Stereo
public import OAI.NumberTheory.ShaFiniteness.Initial.Play
public import OAI.NumberTheory.RankCircuits.Rectangle.Routing

/-!
# Lane resolution of the identity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init.Play

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.EllipticRank.Casting.StageSize ScaleSeq IPred

instance small_hall (h : Hall) : floorG.Small h.I where
  finite := inferInstance
  mod := by (set_option backward.isDefEq.respectTransparency false in
             let q2 : (Hy ℝ) := hnatCast (hcard h.I)
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             let q6 := Slack 600000000
             let q7 := Tropic.Step.zero q5
             have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
             let q10 := Tropic.Step.one q5
             have q11 := Tropic.Step.cmp_link q5 (Scale.v floorG) q6 q10 (@And.right _ _ (@SlackS_cmp _)) q9
             let q12 := Q 100000000
             have q13 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
               (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 2 (Tropic.Step.cost q5 q12) 9 rfl rfl
             have q14 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v floorG) q12) (Q 509999999))
             have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
             have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q10 9 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q13 q15)
             have q19 := fun (q17 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q7 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q12 true q17)
             let q20 := Tropic.Step.two q5
             have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
               (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 3 q12 9 rfl rfl
             have q22 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v floorG) q12) (Q 509999999))
             have q23 := Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ q13 (Tropic.Step.cost_lb q5 q12) q19 q22
             have q25 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
               (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 7 (Tropic.Op.sub q5 q2 q12) 9 rfl rfl
             have q26 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q12)) (Tropic.Op.leSub q5 q2 q12) (Hall.bound h)
             have q37 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
               (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 0 q10 9 rfl rfl
             have q38 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
               (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 1 q2 9 rfl rfl
             have q39 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
               (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
               (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
             have q41 := @Nat.le_of_ble_eq_true (Nat.succ 100000000) 509999999 rfl
             have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Q 509999999) q10) (@Iff.refl _) (Q_gap q41)
             have q43 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
               (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 4 (Q 509999999) 9 rfl rfl
             have q44 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
               (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 5 (Tropic.Step.cost q5 (Q 509999999)) 9 rfl rfl
             have q45 := Tropic.Mag.weak _ _ _ q20 _ _ q43 _ _ q44 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q42) q22
             have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q14)) _ q45
             have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q37)) _ q46
             have q48 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
               (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
             have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q43 q42 q11 _ q47 q48
             have q50 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q6 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
             have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ (@Tropic.spot_intro q5 _ 6 q6 9 rfl rfl) q50 q11 _ (@Tropic.Mag.weak q5 _ _ _ q6 _ (@Tropic.spot_intro q5 _ 6 q6 9 rfl rfl) q10 _ q37 (@And.right _ _ (@SlackS_cmp _)) q9
               (@Tropic.Mag.leftMark q5 _ _ q12 (Tropic.Mag.leftMark _ _ _ _ q14))) (@Tropic.checked q5 _ _ 9 rfl rfl)
             have q53 := fun (q1 : ¬Scale.Mod floorG q2) => have q32 := (fun (q29 : Tropic.Good q5 true true q2) => have q30 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard h.I)) q29 :); (Tropic.Step.cmp_z q5
               (Scale.v floorG) q2 q10 q1 q30 :) :); have q34 := (fun (q24 : ¬Tropic.Cmp q5 q20 q2 q12) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
               (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q25 q26) :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
               (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) q12 _ q21 q2 _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q12))) _ q27 :); (Tropic.Lin.finish q5
               ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
               Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl)
               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))) q28 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q32 :) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
               (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q21 (Classical.byContradiction q34) (Tropic.Step.cmp_z q5 (Scale.v floorG) q2 q10 q1) q22 :); have q36 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q23 _ q35) :);
               have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q38 q1 q11 _ q36 q39 :); have q52 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q49) q51 :); (Tropic.Mag.finish _ _ q52 :)
             exact Classical.byContradiction q53)

variable (u : Play) {x : ℝˢ}

theorem shade_pass (hx : u.z.Width x) (p) : u.z.Pass x x (u.shade p) := by
  refine ⟨hx, hx, NF.ok_panelMask .., ?_⟩
  unfold Params.ht Setup.shade
  rw [NF.ht_panelMask, zero_div, add_zero]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (z u).toSettings
   let q3 := Scale.v q2.sharp
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := max (x - x) 0
   let q7 := Tropic.Op.sub q5 q6 (x - x)
   let q8 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => x - x) (Tropic.fork q5 1 (fun h => x) fun h => q7)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 q6
     (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5)) }
   have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q8 0 (x - x) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 1 x 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 1 x 13 rfl rfl) (Tropic.Op.subRow q5 x x)
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q8 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 0 (x - x) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 3 q6 13 rfl rfl) (Tropic.Op.subRow q5 q6 (x - x))
   have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
   let q14 := Tropic.Step.one q5
   have q16 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
   have q17 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 200000000) (Q 300000000) q14) (@Iff.refl _) (Q_gap q16)
   have q18 := Tropic.Step.cmp_link q5 q2.bar (Q 300000000) q14 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q17)
   have q21 := Tropic.Lin.rzPlus _ _ _ q9 _ (@Tropic.Lin.rzPlus q5 q8 _ (@Tropic.Lin.rzNeg q5 q8 _ q10) _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 4 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 5 _ 13 rfl rfl) q6 _
     (Tropic.spot_intro q5 q8 3 q6 13 rfl rfl) (@Tropic.Op.subRow q5 q6 _)))
   have q22 := Tropic.spot_intro q5 q8 5 (Tropic.Step.zero q5) 13 rfl rfl
   have q23 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
   have q24 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q22 (Tropic.Step.of_zero _ _ true q23)
   have q25 := Tropic.spot_intro q5 q8 4 (Tropic.Op.sub q5 q6 (Tropic.Step.zero q5)) 13 rfl rfl
   have q34 := fun (q20 : ¬Tropic.Good q5 false false q7) => have q26 := (Tropic.Op.maxComp q5 (x - x) (Tropic.Step.zero q5) q20 :); have q27 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q6 (Tropic.Step.zero q5)) true q26 :);
     have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q25 q27) :); have q29 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q7 _ q21) _ q28 :); have q32 := (fun (q30 : Tropic.Good q5 true true q7) => have q31 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q5 (x - x) (Tropic.Step.zero q5)) q30 :); (q20 q31 :) :);
     (Tropic.Lin.finish q5 q8 true q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q8 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
        (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q29 0 (@Tropic.checked q5 q8 _ 13 rfl rfl) q32 :)
   have q40 := fun (q1 : ¬AlmostLE q3 x x) => have q15 := (fun (q13 : ¬Tropic.Cmp q5 q3 q14 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18 :); have q36 := (fun
     (q12 : Tropic.Cmp q5 (Tropic.Step.two q5) q6 q7) => Tropic.Step.cmp_link _ _ _ _ q12 q19 (Classical.byContradiction q34) :); have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q8 2 q7 13 rfl rfl) q36 :);
     have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q37 :);
     (Tropic.Lin.finish q5 q8 false q6 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q38 0 (@Tropic.checked q5 q8 _ 13 rfl rfl) q19 :)
   exact Classical.byContradiction q40)

theorem pane_pass (hx : u.z.Width x) (i) : u.z.Pass x x (u.pane i) :=
  u.shade_pass hx _

theorem swapMat_pass (hx : u.z.Width x) (i j) : u.z.Pass x x (u.swapMat i j) := by
  refine ⟨hx, hx, NF.ok_pm .., ?_⟩
  unfold Params.ht Setup.swapMat Setup.swing
  rw [NF.ht_pm, zero_div, add_zero]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (z u).toSettings
   let q3 := Scale.v q2.sharp
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := max (x - x) 0
   let q7 := Tropic.Op.sub q5 q6 (x - x)
   let q8 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => x - x) (Tropic.fork q5 1 (fun h => x) fun h => q7)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 q6
     (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5)) }
   have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q8 0 (x - x) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 1 x 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 1 x 13 rfl rfl) (Tropic.Op.subRow q5 x x)
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q8 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 0 (x - x) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 3 q6 13 rfl rfl) (Tropic.Op.subRow q5 q6 (x - x))
   have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
   let q14 := Tropic.Step.one q5
   have q16 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
   have q17 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 200000000) (Q 300000000) q14) (@Iff.refl _) (Q_gap q16)
   have q18 := Tropic.Step.cmp_link q5 q2.bar (Q 300000000) q14 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q17)
   have q21 := Tropic.Lin.rzPlus _ _ _ q9 _ (@Tropic.Lin.rzPlus q5 q8 _ (@Tropic.Lin.rzNeg q5 q8 _ q10) _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 4 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 5 _ 13 rfl rfl) q6 _
     (Tropic.spot_intro q5 q8 3 q6 13 rfl rfl) (@Tropic.Op.subRow q5 q6 _)))
   have q22 := Tropic.spot_intro q5 q8 5 (Tropic.Step.zero q5) 13 rfl rfl
   have q23 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
   have q24 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q22 (Tropic.Step.of_zero _ _ true q23)
   have q25 := Tropic.spot_intro q5 q8 4 (Tropic.Op.sub q5 q6 (Tropic.Step.zero q5)) 13 rfl rfl
   have q34 := fun (q20 : ¬Tropic.Good q5 false false q7) => have q26 := (Tropic.Op.maxComp q5 (x - x) (Tropic.Step.zero q5) q20 :); have q27 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q6 (Tropic.Step.zero q5)) true q26 :);
     have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q25 q27) :); have q29 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q7 _ q21) _ q28 :); have q32 := (fun (q30 : Tropic.Good q5 true true q7) => have q31 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q5 (x - x) (Tropic.Step.zero q5)) q30 :); (q20 q31 :) :);
     (Tropic.Lin.finish q5 q8 true q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q8 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
        (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q29 0 (@Tropic.checked q5 q8 _ 13 rfl rfl) q32 :)
   have q40 := fun (q1 : ¬AlmostLE q3 x x) => have q15 := (fun (q13 : ¬Tropic.Cmp q5 q3 q14 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18 :); have q36 := (fun
     (q12 : Tropic.Cmp q5 (Tropic.Step.two q5) q6 q7) => Tropic.Step.cmp_link _ _ _ _ q12 q19 (Classical.byContradiction q34) :); have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q8 2 q7 13 rfl rfl) q36 :);
     have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q37 :);
     (Tropic.Lin.finish q5 q8 false q6 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q38 0 (@Tropic.checked q5 q8 _ 13 rfl rfl) q19 :)
   exact Classical.byContradiction q40)

theorem lane_vx_zero (hx : u.z.Width x) : u.z.vx x x 0 = 0 :=
  u.z.vx_zero (by simpa only [u.shade_empty] using u.shade_pass hx emptyP)

def lane (x) (i) := u.z.vx x x (u.pane i)
def flip (x) (i j) := u.z.vx x x (u.swapMat i j)

theorem legal_lane (x) : Legal (u.lane x) := by unfold lane; exact fun I => plot_fun (α := fun i => NSA.Obj.El u.h.I) (β := fun i x_1 => Sheets.V (z u).toSheets x ⟶ₕ Sheets.V (z u).toSheets x) fun J r x_1 a => Plot.app (α := fun i =>
                                                  NSA.Obj.El (Params.mat (z u).toParams)) (β := fun i x_2 => Sheets.V (z u).toSheets x ⟶ₕ Sheets.V (z u).toSheets x) (Plot.app (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x_2 =>
                                                  NSA.Obj.El (Params.mat (z u).toParams) → Sheets.V (z u).toSheets x ⟶ₕ Sheets.V (z u).toSheets x_2) (Plot.app (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x => (y : NSA.Obj.El
                                                  (fixed ℝ)) → NSA.Obj.El (Params.mat (z u).toParams) → Sheets.V (z u).toSheets x ⟶ₕ Sheets.V (z u).toSheets y) (Plates.legal_vx (z u).toPlates J) (legal_auto x J)) (legal_auto x J))
                                                  (x := fun i => Setup.pane u.toSetup (x_1 i)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 → Prop)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
  (StationField.K ρ.1.2)) (fun ρ => @Matrix.diagonal _ _ (fun a b => Classical.propDecidable (a = b)) _ fun i => ite (ρ.2 i) (h := Classical.propDecidable (ρ.2 i)) 1 0) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × StationField)
  (fun ρ => ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
  (Setup.params u.toSetup).L) (Setup.params u.toSetup).k) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty u.h.1) u.d.5) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2)
  (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.1) J) ‹Plot (α := fun i => NSA.Obj.El u.h.I) (S := internalSpace Dyn) x_1›))))))

theorem sum_lane (hx : u.z.Width x) : (∑ₕ i, u.lane x i) = Hom.id _ := by
  have e := Hom.sum_of_steps (hu := by exact fun I => plot_fun (α := fun i => NSA.Obj.El (IPred u.h.I)) (β := fun i x_1 => Sheets.V (z u).toSheets x ⟶ₕ Sheets.V (z u).toSheets x) fun J r x_1 a => Plot.app (α := fun i => NSA.Obj.El
                                         (Params.mat (z u).toParams)) (β := fun i x_2 => Sheets.V (z u).toSheets x ⟶ₕ Sheets.V (z u).toSheets x) (Plot.app (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x_2 => NSA.Obj.El (Params.mat
                                         (z u).toParams) → Sheets.V (z u).toSheets x ⟶ₕ Sheets.V (z u).toSheets x_2) (Plot.app (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x => (y : NSA.Obj.El (fixed ℝ)) → NSA.Obj.El (Params.mat
                                         (z u).toParams) → Sheets.V (z u).toSheets x ⟶ₕ Sheets.V (z u).toSheets y) (Plates.legal_vx (z u).toPlates J) (legal_auto x J)) (legal_auto x J)) (x := fun i => Setup.shade u.toSetup (x_1 i))
                                         (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 → Prop)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (StationField.K ρ.1.2)) (fun ρ => @Matrix.diagonal _ _ (fun a b =>
    Classical.propDecidable (a = b)) _ fun i => ite (ρ.2 i) (h := Classical.propDecidable (ρ.2 i)) 1 0) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Setup.params u.toSetup).L) (Setup.params u.toSetup).k) J)
    (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop)
    (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.1) u.d.5) J) ‹Plot (α := fun i =>
    NSA.Obj.El (IPred u.h.I)) (S := internalSpace Dyn) x_1›))))) (hf := by exact fun I => legal_lane u x I) (fun p => u.z.vx x x (u.shade p)) (u.lane x)
    (fun p i hi => by
      rw [u.shade_plus hi, u.z.vx_add (u.pane_pass hx i) (u.shade_pass hx p)]
      rfl)
  rw [u.shade_full, u.shade_empty, u.lane_vx_zero hx, add_zero, u.z.vx_one hx] at e
  exact e.symm

theorem stereo (hx : u.z.Width x) : Stereo (u.lane x) (u.flip x) where
  legal_p := u.legal_lane x
  full := u.sum_lane hx
  square i := by
    unfold lane
    rw [←u.z.vx_mul (u.pane_pass hx i) (u.pane_pass hx i), u.pane_square]
  disj {i j} h := by
    unfold lane
    rw [←u.z.vx_mul (u.pane_pass hx i) (u.pane_pass hx j), u.pane_disj h, u.lane_vx_zero hx]
  inj i j := by
    have s := u.swapMat_pass hx i j
    have eq : (u.flip x i j).comp (u.flip x i j) = Hom.id _ := by
      unfold flip
      rw [←u.z.vx_mul s s, u.swapMat_sq, u.z.vx_one hx]
    intro _ a b h
    simpa [← Hom.comp_apply, eq] using congrArg (fun t => u.flip x i j t) h
  move i j := by
    unfold flip lane
    have s := u.swapMat_pass hx i j
    rw [←u.z.vx_mul s (u.pane_pass hx i), ←u.z.vx_mul (u.pane_pass hx j) s, u.swapMat_pane]

end OAI.NumberTheory.ShaFiniteness.Init.Play
