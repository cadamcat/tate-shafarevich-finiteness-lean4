-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Fits

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
    (X Y Z W : E.Ray)

def gap :=
  X.d2 Y + Y.d2 Z + Z.d2 W + W.d2 X - X.d2 Z - Y.d2 W

structure Thin (p : G.R) (X Y Z W : E.Ray) : Prop where
  cheap : gap X Y Z W ≺ₐ[p] 1

/-- Quad gap (edges minus diagonals squared distances) pays for unequal
sums on diagonals and for strict superadditivity against adjacent vertex. -/
theorem gap_split :
    (X+Z).d2 (Y+W) + 2*(Y.pair (X+Z) - Y.pair X - Y.pair Z)
      ≤ gap X Y Z W := by
  have a := (X+Z).super Y W
  have b := W.super X Z
  rw [Ray.pair_comm (X+Z) Y,(X+Z).pair_comm W] at a
  unfold gap
  simp only [Ray.d2_formula,Ray.energy_add,X.pair_comm Y,Z.pair_comm W]
  linarith only [a,b]

theorem gap_sq : (X+Z).d2 (Y+W) ≤ gap X Y Z W := by
  linarith only [gap_split X Y Z W,Y.super X Z]

theorem gap_nn : 0 ≤ gap X Y Z W :=
  le_trans (Ray.d2_nonneg ..) (gap_sq ..)

variable {p : G.R} {X Y Z W : E.Ray}

theorem Thin.near (h : Thin p X Y Z W) : X+Z ≈ᵣ[p] Y+W := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Ray.d2 (X + Z) (Y + W)
   have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => gap X Y Z W) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Tropic.Op.sub q4 q5 (gap X Y Z W)) }) 0
     (gap X Y Z W) 7 rfl rfl
   have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => gap X Y Z W) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Tropic.Op.sub q4 q5 (gap X Y Z W)) }) 3
     (Tropic.Op.sub q4 q5 (gap X Y Z W)) 7 rfl rfl
   have q8 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (gap X Y Z W))) (Tropic.Op.leSub q4 q5 (gap X Y Z W)) (@gap_sq G κ C E X Y Z W)
   have q10 := Tropic.Lin.ofGood q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => gap X Y Z W) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Tropic.Op.sub q4 q5 (gap X Y Z W)) }) true q5 true
     (Tropic.Op.sub q4 q5 (gap X Y Z W)) (Tropic.Pack.spot (Nat.pow 7 3)) q7 q8
   have q16 := @Iff.mp _ (¬Tropic.Cmp q4 p (Tropic.Step.one q4) (gap X Y Z W)) (Iff.refl (¬Grow p 1 (gap X Y Z W))) (cheap h)
   have q24 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => gap X Y Z W) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Tropic.Op.sub q4 q5 (gap X Y Z W)) }) 1
     (Tropic.Step.one q4) 7 rfl rfl
   have q26 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => gap X Y Z W) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Tropic.Op.sub q4 q5 (gap X Y Z W)) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q28 := fun (q1 : ¬Ray.Near p (X + Z) (Y + W)) => have q15 := (fun (q14 : ¬Tropic.Cmp q4 p (Tropic.Step.one q4) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q14) :); have q19 := (fun (q13 : Tropic.Good q4 true true q5) =>
     have q17 := (Tropic.Step.sign_zero q4 q5 (@Ray.d2_nonneg G κ C E (X + Z) (Y + W)) q13 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q16) q17 :) :); have q21 := (fun (q2 : ¬Tropic.Cmp q4
     (Tropic.Step.two q4) q5 (gap X Y Z W)) => have q9 := (Tropic.Lin.ofSmall q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => gap X Y Z W) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
     Tropic.Op.sub q4 q5 (gap X Y Z W)) }) true q5 true (gap X Y Z W) (Tropic.Pack.spot (Nat.pow 7 0)) q6 q2 :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q9 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 3))) q10 :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q5 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) q5 _
     (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) _ q11 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => gap X Y Z W) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
     (fun h => q5) fun h => Tropic.Op.sub q4 q5 (gap X Y Z W)) }) true q5 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
     (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q12 0
     (@Tropic.checked q4 _ _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q16) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q21) q22 :); have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ p p _ _ q24 q5 _ (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q16)
     (@Tropic.Mag.rootMark q4 p)) _ (@Tropic.Mag.weak q4 _ p _ q5 _ (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) _ _ q6 (Classical.byContradiction q21) q22 (@Tropic.Mag.twoMark q4 p)) :);
     have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q24 q16 q23 _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
   exact Classical.byContradiction q28)

theorem Thin.pair (h : Thin p X Y Z W) :
    Y.pair (X+Z) =ₐ[p] Y.pair X + Y.pair Z := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Ray.pair Y X + Ray.pair Y Z
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := Tropic.Op.sub q5 q2 (Ray.pair Y (X + Z))
   let q8 := Ray.pair Y (X + Z) - q2
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q10 : (Tropic.Basis q5) := { base := 39, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => gap X Y Z W) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q8)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                      q7) fun h => Ray.pair Y X) (Tropic.fork q5 5 (fun h => Ray.pair Y Z) fun h => q2))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Ray.pair Y (X + Z) - Ray.pair Y X) (Tropic.fork q5 8 (fun h =>
     Ray.pair Y (X + Z)) fun h => Ray.pair Y (X + Z) - Ray.pair Y X - Ray.pair Y Z)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => 2 * (Ray.pair Y (X + Z) - Ray.pair Y X - Ray.pair Y Z)) fun h => Ray.d2 (X + Z) (Y + W)) (Tropic.fork q5 12
     (fun h => Ray.d2 (X + Z) (Y + W) + 2 * (Ray.pair Y (X + Z) - Ray.pair Y X - Ray.pair Y Z)) fun h => Tropic.Op.sub q5 (Ray.d2 (X + Z) (Y + W) + 2 * (Ray.pair Y (X + Z) - Ray.pair Y X - Ray.pair Y Z)) (gap X Y Z W)))) }
   have q11 := Tropic.spot_intro q5 q10 4 (Ray.pair Y X) 39 rfl rfl
   have q12 := Tropic.spot_intro q5 q10 5 (Ray.pair Y Z) 39 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ (Tropic.spot_intro q5 q10 6 q2 39 rfl rfl) (@Eq.refl (Scale.R G) q2)
   have q14 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) 2
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 7 _ 39 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro q5 q10 8 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)) 2) _
     (@Tropic.Lin.rzTimes q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 9 _ 39 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q5 q10 7 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)) 2)
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 q10 _ _ (@Tropic.spot_intro q5 q10 10 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 9 _ 39 rfl rfl) 1 2 (@Tropic.Op.scaleMul q5 _ _ _ 1 2 rfl (@Tropic.Op.castRow q5 2))) _
     (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 11 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 10 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 12 _ 39 rfl rfl) rfl))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 13 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 0 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 12 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.rzTimes q5 q10 _ (@Tropic.Lin.radd q5 q10 q7 _ (@Tropic.spot_intro q5 q10 3 q7 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 8 _ 39 rfl rfl) q2 _ (Tropic.spot_intro q5 q10 6 q2 39 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) 2)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   have q19 := Tropic.spot_intro q5 q10 0 (gap X Y Z W) 39 rfl rfl
   have q21 := Tropic.spot_intro q5 q10 11 (Ray.d2 (X + Z) (Y + W)) 39 rfl rfl
   have q22 := Tropic.Lin.ofGood _ _ true q7 false _ _ q21 (@Ray.d2_nonneg G κ C E (X + Z) (Y + W))
   have q23 := Tropic.spot_intro q5 q10 13 (Tropic.Op.sub q5 (Ray.d2 (X + Z) (Y + W) + 2 * (Ray.pair Y (X + Z) - Ray.pair Y X - Ray.pair Y Z)) (gap X Y Z W)) 39 rfl rfl
   have q24 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ray.d2 (X + Z) (Y + W) + 2 * (Ray.pair Y (X + Z) - Ray.pair Y X - Ray.pair Y Z)) (gap X Y Z W))) (@Tropic.Op.leSub q5 _ _) (@gap_split G κ C E X Y Z W)
   have q25 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 11)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q23 q24)
   have q28 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzPlus q5 q10 _ (@Tropic.Lin.radd q5 q10 q8 _ (Tropic.spot_intro q5 q10 2 q8 39 rfl rfl) q2 _ (Tropic.spot_intro q5 q10 6 q2 39 rfl rfl) _ _
     (@Tropic.spot_intro q5 q10 8 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ (@Tropic.Lin.radd q5 q10 q7 _ (@Tropic.spot_intro q5 q10 3 q7 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 8 _ 39 rfl rfl) q2 _
     (Tropic.spot_intro q5 q10 6 q2 39 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
   have q33 := @Iff.mp _ (¬Tropic.Cmp q5 p (Tropic.Step.one q5) (gap X Y Z W)) (Iff.refl (¬Grow p 1 (gap X Y Z W))) (cheap h)
   have q44 := Tropic.spot_intro q5 q10 1 (Tropic.Step.one q5) 39 rfl rfl
   have q47 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))))))) 39 rfl rfl
   have q49 := fun (q1 : ¬AlmostEq p (Ray.pair Y (X + Z)) q2) => have q32 := (fun (q31 : ¬Tropic.Cmp q5 p (Tropic.Step.one q5) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) :); have q36 := (fun (q27 : ¬Tropic.Cmp q5 q6 q8 q7) => have q29 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q10 3 q7 39 rfl rfl) q27 :);
     have q30 := (Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))) q29 :); (Tropic.Lin.finish q5 q10 false q8 false (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q5 q10 2 q8 39 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) q30 0 (@Tropic.checked q5 q10 _ 39 rfl rfl) q34 :) :);
     have q39 := (fun (q26 : Tropic.Good q5 true false q7) => have q37 := (Tropic.Step.sign_zero _ _ q26 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q2 _) (@Ray.super G κ C E Y X Z)) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q36) q34 q37 :) :); have q41 := (fun (q3 : ¬Tropic.Cmp q5 q6 q7 (gap X Y Z W)) => have q20 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q18) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q3) :); (Tropic.Lin.finish q5 q10 true q7 false (Tropic.Pack.spot (Nat.pow 39 3)) (@Tropic.spot_intro q5 _ 3 q7 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) 2)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 39 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 9)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot
     (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 12)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))) 2)))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q25) 1 (@Tropic.checked q5 q10 _ 39 rfl rfl) q39 :) :);
     have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q42 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _
     (Tropic.spot_intro q5 q10 2 q8 39 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.rootMark q5 p) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q5 q10 p _
     (@Tropic.Mag.weak q5 q10 p q6 q8 _ (Tropic.spot_intro q5 q10 2 q8 39 rfl rfl) q7 _ (Tropic.spot_intro q5 q10 3 q7 39 rfl rfl) (Classical.byContradiction q36) q34 (@Tropic.Mag.twoMark q5 p)) _ (@Tropic.Mag.weak q5 q10 p q6 q7 _
     (Tropic.spot_intro q5 q10 3 q7 39 rfl rfl) _ _ q19 (Classical.byContradiction q41) q42 (@Tropic.Mag.twoMark q5 p))) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q44 q33 q43 _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :)
   exact Classical.byContradiction q49)

theorem gap_eq (X Y Z W : E.Ray) :
    gap X Y Z W = E.stat (fun w => (X w).quadGap (Y w) (Z w) (W w)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_quadGap J) (Plot.app (E.legal_V J) ‹Plot x›)) (Plot.app (Plot.app
                                                                          (Ray.legal_val J) (legal_auto X J)) ‹Plot x›)) (Plot.app (Plot.app (Ray.legal_val J) (legal_auto Y J)) ‹Plot x›)) (Plot.app (Plot.app (Ray.legal_val J)
                                                                          (legal_auto Z J)) ‹Plot x›)) (Plot.app (Plot.app (Ray.legal_val J) (legal_auto W J)) ‹Plot x›)) := by
  unfold gap; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.d (X.val w) (Y.val w) ^ 2 + Flag.d (Y.val w) (Z.val w) ^ 2 + Flag.d (Z.val w) (W.val w) ^ 2 + Flag.d (W.val w) (X.val w) ^ 2 - Flag.d (X.val w) (Z.val w) ^ 2 - Flag.d (Y.val w)
                 (W.val w) ^ 2 = Flag.quadGap (X.val w) (Y.val w) (Z.val w) (W.val w) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q1 := Stat.add (@Stat.add G κ C E _ _ _ _ (@Stat.add G κ C E _ _ _ _ (@Ray.stat_d2 G κ C E X Y) (@Ray.stat_d2 G κ C E Y Z)) (@Ray.stat_d2 G κ C E Z W)) (@Ray.stat_d2 G κ C E W X)
                  have q2 := Stat.sub (Stat.sub q1 (@Ray.stat_d2 G κ C E X Z)) (@Ray.stat_d2 G κ C E Y W)
                  have q20 := fun (q3 : Probe) => have q18 := (fun (q4 : Probe) (q5 : NSA.Obj.El (Arr q4.obj q3.obj)) (q6 : NSA.Obj.El q4.obj → NSA.Obj.El E.Ω) (q7 : Plot q6) => have q8 := (Plot.app (@Flag.legal_quadGap G κ C q4) (Plot.app
                    (@legal_V G κ C E q4) q7) :); have q9 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q4 :); have q10 := (Plot.app (Plot.app (@Ray.legal_val G κ C E q4) q9) q7 :); have q11 := (@legal_auto _ _ _
                    (@Ray.instAllLegal G κ C E) Y q4 :); have q12 := (Plot.app (Plot.app (@Ray.legal_val G κ C E q4) q11) q7 :); have q13 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q4 :); have q14 := (Plot.app (Plot.app
                    (@Ray.legal_val G κ C E q4) q13) q7 :); have q15 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) W q4 :); have q16 := (Plot.app (Plot.app (@Ray.legal_val G κ C E q4) q15) q7 :); (Plot.app (Plot.app (Plot.app
                    (Plot.app q8 q10) q12) q14) q16 :) :); (@plot_fun q3 (fun i => NSA.Obj.El E.Ω) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x =>
                                                              Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => Flag.quadGap (X.val w) (Y.val w) (Z.val w) (W.val w)) q18 :)
                  exact Stat.same q2 (eval_stat q20) (id q0))); intro; rfl

/-- Normalized integrated squared excess outside radius b (for moderate b ≥ 0). -/
def smoke (X : E.Ray) (b : ℝˢ) :=
  E.stat (fun w => (X w).excess 0 (G.res b)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_excess J) (Plot.app (E.legal_V J) ‹Plot x›)) (Plot.app (Plot.app (Ray.legal_val J)
                                                   (legal_auto X J)) ‹Plot x›)) (Plot.app (Flag.legal_zero J) (Plot.app (E.legal_V J) ‹Plot x›))) (legal_auto (Scale.res G b) J))

theorem smoke_nn (X : E.Ray) (b) : 0 ≤ smoke X b := by
  unfold smoke; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), 0 ≤ Flag.excess (X.val w) 0 (Scale.res G b) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q13 := fun (q1 : Probe) => have q11 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El E.Ω) (q5 : Plot q4) => have q6 := (Plot.app (@Flag.legal_excess G κ C q2) (Plot.app
                      (@legal_V G κ C E q2) q5) :); have q7 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q2 :); have q8 := (Plot.app (Plot.app (@Ray.legal_val G κ C E q2) q7) q5 :); have q9 := (Plot.app (@Flag.legal_zero G κ C q2)
                      (Plot.app (@legal_V G κ C E q2) q5) :); have q10 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (Scale.res G b) q2 :); (Plot.app (Plot.app (Plot.app q6 q8) q9) q10 :) :);
                      (@plot_fun q1 (fun i => NSA.Obj.El E.Ω) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                         (fun i w => Flag.excess (X.val w) 0 (Scale.res G b)) q11 :)
                    exact Stat.le (@stat_zero G κ C E) (eval_stat q13) (id q0))); intro; unfold Flag.excess; positivity
