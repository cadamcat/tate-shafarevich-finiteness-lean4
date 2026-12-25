-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Op.House

/-! # Operator cost calculus -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

variable {n : ℕˢ}

theorem cast_nonneg (n : ℕˢ) : 0 ≤ (n : ℝˢ) := trop_hnatCast n

theorem cast_pos (h : 1 ≺ (n : ℝˢ)) : 0 < (n : ℝˢ) := by
  have := cast_nonneg n
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   have q4 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (hnatCast n)
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q8 := Iff.refl (@Not (@Grow (Hy ℝ) _ _ 2 (hnatCast n) 1))
   have q9 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (hnatCast n) (Tropic.Step.one q3)) q8 h
   have q10 := fun (q5 : Tropic.Good q3 true true (hnatCast n)) => have q6 := (Tropic.Step.sign_zero q3 (hnatCast n) (trop_hnatCast n) q5 :); (Tropic.Step.cmp_z _ _ _ _ q9 q6 :)
   have q11 := @Iff.mpr (@LT.lt (Hy ℝ) _ 0 (hnatCast n)) (¬Tropic.Good q3 true true (hnatCast n)) q4 q10
   have q12 := fun (q1 : @Not (@LT.lt (Hy ℝ) _ 0 (hnatCast n))) => q1 q11
   exact Classical.byContradiction q12)

theorem st_div_of_small {x : ℝˢ} (_hn : 1 ≺ (n : ℝˢ)) (hx : x ≺ (n : ℝˢ)) :
    HasSt (x / n) 0 := by
  refine HasSt.zero.of_approx ?_
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := x / hnatCast n
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q8 := Tropic.Step.two q6
   let q9 := q3 - 0
   let q10 := Tropic.Step.zero q6
   let q11 := Tropic.Step.one q6
   let q12 := Tropic.Op.inv q6 (hnatCast n)
   let q13 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => x) (Tropic.fork q6 1 (fun h => hnatCast n) fun h => q11)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q12) fun h => q3) (Tropic.fork q6 5
     (fun h => q9) fun h => q10)) }
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 5 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q13 6 q10 13 rfl rfl) _ _ (Tropic.spot_intro q6 q13 4 q3 13 rfl rfl) (Tropic.Op.subRow q6 q3 q10)
   have q15 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q16 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q6 q13 6 q10 13 rfl rfl) rfl
   have q24 := fun (q22 : Tropic.Good q6 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q22)
   have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q13 2 q11 13 rfl rfl)
   have q32 := Tropic.spot_intro q6 q13 1 (hnatCast n) 13 rfl rfl
   have q33 := @Iff.mp _ (¬Tropic.Cmp q6 q8 (hnatCast n) x) (Iff.refl (¬Grow 2 (hnatCast n) x)) hx
   have q34 := Tropic.Mag.ofInv _ _ _ _ q32 _ _ (Tropic.spot_intro q6 q13 3 q12 13 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q12) (Tropic.Step.cmp_z _ _ _ _ q33)
   have q35 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q34)
   have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q31) _ q35
   have q38 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))))) 13 rfl rfl
   have q40 := fun (q1 : ¬AlmostEq 2 q3 0) => have q21 := (fun (q20 : ¬Tropic.Cmp q6 q8 q11 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 :); have q27 := (fun
     (q7 : ¬Tropic.Cmp q6 q8 q9 q3) => have q17 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q13 4 q3 13 rfl rfl) q7 :); have q18 := (@Tropic.Lin.plus.{0} q6 q13 false q9 (Tropic.Pack.spot (Nat.pow 13 6)) q16
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q17 :); have q19 := (Tropic.Lin.plus q6 q13 false q9 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q15 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q18 :); (Tropic.Lin.finish q6 q13 false q9 true (Tropic.Pack.spot
     (Nat.pow 13 5)) (@Tropic.spot_intro q6 _ 5 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q19 0 (@Tropic.checked q6 q13 _ 13 rfl rfl) q25 :) :); have q30 := (fun
     (q4 : Tropic.Good q6 false false x) => have q28 := (Tropic.Step.prod_left q6 x q12 q3 (Tropic.Op.divRow q6 x (hnatCast n)) q4 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q25 q28 :) :);
     have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q13 q8 _ (@Tropic.Mag.ofMul q6 q13 x _ (@Tropic.spot_intro q6 q13 0 x 13 rfl rfl) q12 _ (Tropic.spot_intro q6 q13 3 q12 13 rfl rfl) q3 _
     (Tropic.spot_intro q6 q13 4 q3 13 rfl rfl) (Tropic.Op.divRow q6 x (hnatCast n)) (@Tropic.Step.cmp_link q6 q8 q9 q3 (Classical.byContradiction q27) q25))) _ (@Tropic.Mag.plus q6 q13 q8 _ (@Tropic.Mag.weak q6 q13 q8 q8 q11 _
     (Tropic.spot_intro q6 q13 2 q11 13 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 5 q9 13 rfl rfl) (Classical.byContradiction q21) q24 (@Tropic.Mag.rootMark q6 q8)) _ (@Tropic.Mag.weak q6 q13 q8 q8 q9 _
     (Tropic.spot_intro q6 q13 5 q9 13 rfl rfl) q3 _ (Tropic.spot_intro q6 q13 4 q3 13 rfl rfl) (Classical.byContradiction q27) q25 (@Tropic.Mag.rootMark q6 q8))) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q13 0 x 13 rfl rfl) _ _ q32 q33 q30 _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) q38 :); (Tropic.Mag.finish _ _ q39 :)
   exact Classical.byContradiction q40)

theorem st_std_div (hn : 1 ≺ (n : ℝˢ)) (x : ℝ) : HasSt (std x / (n : ℝˢ)) 0 :=
  st_div_of_small hn (by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                          let q6 := Tropic.Step.two q5
                          have q8 := Iff.refl (@Not (@Grow (Hy ℝ) _ _ 2 (hnatCast n) 1))
                          have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (hnatCast n) (Tropic.Step.one q5)) q8 hn
                          have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => std x) }) 1 (hnatCast n) 7 rfl rfl
                          have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => std x) }) 2 (std x) 7 rfl rfl
                          have q16 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => std x) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                          have q17 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => std x) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                          have q19 := fun (q1 : ¬Much 2 (std x) (hnatCast n)) => have q7 := (fun (q3 : ¬Tropic.Cmp q5 q6 (hnatCast n) (std x)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q10 := (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q11 := (Tropic.Step.cmp_link q5 q6 (std x) (Tropic.Step.one q5) (@And.left _ _ (@trop_std x)) q10 :);
                            have q14 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q13 (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rootMark q5 q6) :); have q15 := (Tropic.Mag.weak _ _ _ q6 _ _ q13 _ _
                            (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) (@And.left _ _ (@trop_std x)) q10 (Tropic.Mag.rootMark q5 q6) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q12 q9 q11 _
                            (Tropic.Mag.plus _ _ _ _ q14 _ q15) q17 :); (Tropic.Mag.finish _ _ q18 :)
                          exact Classical.byContradiction q19))

variable [NumberField K]

theorem Good.hasSt (h : A.Good n) : HasSt (A.logHouse / n) (A.cost n) := by
  have := h.bound
  apply has_sts; (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 _ _ _
                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q3 := logHouse A / hnatCast n
                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                  let q7 := Tropic.Step.one q6
                  have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                  let q12 := Tropic.Step.two q6
                  have q15 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast n) (Tropic.fork q6 3 (fun h => Tropic.Op.inv q6 (hnatCast n))
                    fun h => logHouse A)) }) 2 (hnatCast n) 11 rfl rfl
                  have q16 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast n) (Tropic.fork q6 3 (fun h => Tropic.Op.inv q6 (hnatCast n))
                    fun h => logHouse A)) }) 3 (Tropic.Op.inv q6 (hnatCast n)) 11 rfl rfl
                  have q17 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Op.inv q6 (hnatCast n))
                  have q21 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast n) (Tropic.fork q6 3 (fun h => Tropic.Op.inv q6 (hnatCast n))
                    fun h => logHouse A)) }) 0 q7 11 rfl rfl
                  have q22 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast n) (Tropic.fork q6 3 (fun h => Tropic.Op.inv q6 (hnatCast n))
                    fun h => logHouse A)) }) 1 q3 11 rfl rfl
                  have q23 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast n) (Tropic.fork q6 3 (fun h => Tropic.Op.inv q6 (hnatCast n)) fun h =>
                    logHouse A)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                    (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                  have q25 := fun (q1 : ¬Grow 2 q3 1) => have q13 := (fun (q10 : Tropic.Good q6 false false (logHouse A)) => have q11 := (Tropic.Step.prod_left q6 (logHouse A) (Tropic.Op.inv q6 (hnatCast n)) q3 (Tropic.Op.divRow q6
                    (logHouse A) (hnatCast n)) q10 :); (Tropic.Step.cmp_z q6 q12 q3 q7 q1 q11 :) :); have q14 := (Tropic.Step.cmp_link q6 q12 (logHouse A) (hnatCast n) this q13 :); have q18 := (Tropic.Mag.negUnit _ _ _
                    (Tropic.Mag.ofInv _ _ _ _ q15 _ _ q16 q17 q14) :); have q19 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 11 rfl rfl))) _
                    (Tropic.Mag.ofUnit _ _ q12 _ q18) :); have q20 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q12 _ (@Tropic.Mag.ofMul q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) _ _ q16 q3 _
                    (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) (Tropic.Op.divRow q6 (logHouse A) (hnatCast n)) (@Tropic.Step.cmp_z q6 q12 q3 q7 q1))) _ (@Tropic.Mag.weak q6 _ q12 q12 _ _
                    (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) _ _ q15 this q13 (@Tropic.Mag.rootMark q6 q12)) :); have q24 := (Tropic.Mag.forceOut _ _ _ q12 _ _ q21 _ _ q22 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q19 _ q20) q23 :);
                    (Tropic.Mag.finish _ _ q24 :)
                  exact Classical.byContradiction q25)

theorem Good.cost_nonneg (h : A.Good n) : 0 ≤ A.cost n :=
  (HasSt.zero.le h.hasSt).mpr (.of_le (div_nonneg A.logHouse_nonneg (cast_nonneg n)))

theorem From.good {S' : NSA.Obj.{0}} {G' : Type} [Group G'] [HIdx S'] {C : Op S' K G'}
    (h : A.From C) (hs : A.FiniteSupport) (k : C.Good n) : A.Good n := by
  refine ⟨hs, h.integral k.integral, ?_⟩
  have := h.logHouse_le
  have := A.logHouse_nonneg
  have := k.bound
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _ _ _ _ qi2 qi3
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := logHouse A
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Op.sub q6 q3 (logHouse C)
   let q8 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => hnatCast n) fun h => q3) (Tropic.fork q6 2 (fun h => logHouse C) fun h => q7) }
   have q10 := @Iff.mp _ (Tropic.Good q6 true true q7) (Tropic.Op.leSub q6 q3 (logHouse C)) qi2
   have q11 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q8 3 q7 7 rfl rfl) q10
   let q15 := Tropic.Step.two q6
   have q25 := Tropic.checked q6 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q27 := fun (q1 : ¬Grow 2 q3 (hnatCast n)) => have q17 := (fun (q14 : Tropic.Good q6 true true q3) => Tropic.Step.cmp_z q6 q15 q3 (hnatCast n) q1 (Tropic.Step.sign_zero q6 q3 qi3 q14) :); have q19 := (fun
     (q4 : ¬Tropic.Promo q6 true q3 (logHouse C)) => have q9 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q8 2 (logHouse C) 7 rfl rfl) q4 :); have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 2))) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q11 :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _
     (@Tropic.spot_intro q6 _ 2 _ 7 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q12 :); (Tropic.Lin.finish q6 q8 true q3 true (Tropic.Pack.spot (Nat.pow 7 1))
     (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q13 0 (@Tropic.checked q6 q8 _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q19) :); have q21 := (Tropic.Step.cmp_link _ q15 _ _ q20 (Tropic.Step.cmp_z q6 q15 q3 (hnatCast n) q1) :); have q22 := (Tropic.Step.cmp_link q6 q15 (logHouse C) (hnatCast n) this q21 :);
     have q23 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q8 2 (logHouse C) 7 rfl rfl) _ _ (Tropic.spot_intro q6 q8 0 (hnatCast n) 7 rfl rfl) this q21 (Tropic.Mag.rootMark q6 q15) :); have q24 := (Tropic.Mag.weak _ _ _ q15 _ _
     (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q8 2 (logHouse C) 7 rfl rfl) q20 (Tropic.Step.cmp_z q6 q15 q3 (hnatCast n) q1) (Tropic.Mag.rootMark q6 q15) :); have q26 := (Tropic.Mag.forceOut _ _ _ q15 _ _
     (Tropic.spot_intro q6 q8 0 (hnatCast n) 7 rfl rfl) _ _ (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) q1 q22 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :)
   exact Classical.byContradiction q27)

theorem From.cost_le {S' : NSA.Obj.{0}} {G' : Type} [Group G'] [HIdx S'] {C : Op S' K G'}
    (h : A.From C) (hs : A.FiniteSupport) (k : C.Good n) : A.cost n ≤ C.cost n :=
  ((h.good hs k).hasSt.le k.hasSt).mpr
    (.of_le (div_le_div_of_nonneg_right h.logHouse_le (cast_nonneg n)))

theorem Binary.good (h : A.Binary) (hs : A.FiniteSupport) : A.Good n :=
  ⟨hs, h.integral, by rw [h.logHouse]; (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                        have q6 := fun (q1 : @Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 0 (hnatCast n))) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (hnatCast n) q1 rfl
                                        exact Classical.byContradiction q6)⟩

theorem Binary.cost (h : A.Binary) (n : ℕˢ) : A.cost n = 0 := by
  rw [Op.cost, h.logHouse, zero_div]
  exact HasSt.zero.sts_eq

theorem Good.piece (h : A.Good n) (g : G) : (A.piece g).Good n :=
  (piece_from A g).good (pure_piece A g).supp h

theorem Good.cost_piece_le (h : A.Good n) (g : G) : (A.piece g).cost n ≤ A.cost n :=
  (piece_from A g).cost_le (pure_piece A g).supp h

theorem Good.neg (h : A.Good n) : (-A).Good n :=
  ⟨h.supp.neg, h.integral.neg, by rw [logHouse_neg]; exact h.bound⟩

@[simp] theorem cost_neg (A : Op S K G) (n : ℕˢ) : (-A).cost n = A.cost n := by simp [cost]

@[simp] theorem good_zero : (0 : Op S K G).Good n :=
  (binary_zero).good pure_zero.supp

@[simp] theorem cost_zero (n : ℕˢ) : (0 : Op S K G).cost n = 0 :=
  (binary_zero).cost n

@[simp] theorem good_one : (1 : Op S K G).Good n :=
  (binary_one).good pure_one.supp

@[simp] theorem cost_one (n : ℕˢ) : (1 : Op S K G).cost n = 0 :=
  (binary_one).cost n

@[simp] theorem good_mask (f : IPred S) : (mask f : Op S K G).Good n :=
  (binary_mask f).good (pure_mask f).supp

@[simp] theorem cost_mask (n : ℕˢ) (f : IPred S) : (mask f : Op S K G).cost n = 0 :=
  (binary_mask f).cost n

@[simp] theorem good_gate (g : G) : (gate g : Op S K G).Good n :=
  (binary_gate g).good (finiteSupport_gate g)

@[simp] theorem cost_gate (n : ℕˢ) (g : G) : (gate g : Op S K G).cost n = 0 :=
  (binary_gate g).cost n

variable [Fits S n]

set_option maxHeartbeats 4000000 in
theorem Bdd.good {x : ℝˢ} {c : ℝ} (h : A.Bdd x) (hs : A.FiniteSupport)
    (hi : A.Integral) (hx : HasSt (x / n) c) (hc : 0 ≤ c) :
    A.Good n ∧ A.cost n ≤ c := by
  have hn := cast_pos (Fits.large S (n := n))
  have hm : HasSt (max x 0 / n) c := by
    simpa [←max_div_div_right hn.le, hc] using hx.max HasSt.zero
  have le := (h.mono (le_max_left x 0)).logHouse_le (le_max_right ..)
  have hg : A.Good n := ⟨hs, hi, by have := A.logHouse_nonneg; have := hm.bdd; (set_option backward.isDefEq.respectTransparency false in
                                                                                rename_i qi1 _ _ _ _ qi2
                                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                let q3 := logHouse A
                                                                                let q4 : (Hy ℝ) := hnatCast n
                                                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                let q7 := max x 0
                                                                                let q8 := Tropic.Step.zero q6
                                                                                let q9 := Tropic.Op.sub q6 q7 q8
                                                                                let q10 := Tropic.Op.sub q6 q3 q7
                                                                                let q11 := Tropic.Op.inv q6 q4
                                                                                let q12 := x / q4
                                                                                let q13 := q7 / q4
                                                                                let q14 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q8) fun h =>
                                                                                                                   q7)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q3) (Tropic.fork q6 5 (fun h => Tropic.Op.sub q6 q7 x)
                                                                                                                   fun h => x))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => q4) fun h => Tropic.Step.one q6)
                                                                                  (Tropic.fork q6 9 (fun h => q11) fun h => q12)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q12 - EmbedStd.up c) fun h => q13) (Tropic.fork q6 13
                                                                                  (fun h => EmbedStd.up c) fun h => q13 - EmbedStd.up c))) }
                                                                                have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q8 15 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q6 q14 2 q7 15 rfl rfl) (Tropic.Op.subRow q6 q7 q8)
                                                                                have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 3 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q7 15 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q6 q14 4 q3 15 rfl rfl) (Tropic.Op.subRow q6 q3 q7)
                                                                                have q17 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                                                                                have q18 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q8)
                                                                                have q19 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q14 1 q8 15 rfl rfl) q18
                                                                                have q20 := Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q19
                                                                                let q22 := Tropic.Step.two q6
                                                                                have q23 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 5 _ 15 rfl rfl) x _
                                                                                  (@Tropic.spot_intro q6 q14 6 x 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q14 2 q7 15 rfl rfl) (@Tropic.Op.subRow q6 q7 x)) _ q16)
                                                                                have q29 := fun (q25 : Tropic.Good q6 false false q4) => have q26 := (Iff.mpr (Tropic.Step.inv_good q6 q4 q11 rfl false false) q25 :); have q27 := (Iff.mp
                                                                                  (Tropic.Step.inv_good q6 q4 q11 rfl true true) (Tropic.Step.of_zero _ _ true q26) :);
                                                                                  (@Iff.mp (0 < q4) (¬Tropic.Good q6 true true q4) (Tropic.Op.ltNot q6 q8 q4) hn q27 :)
                                                                                have q30 := Tropic.spot_intro q6 q14 8 (Tropic.Step.one q6) 15 rfl rfl
                                                                                have q31 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q30)
                                                                                have q32 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q14 7 q4 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 9 q11 15 rfl rfl) rfl q29
                                                                                have q36 := fun (q34 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q4) (¬Tropic.Good q6 true true q4) (Tropic.Op.ltNot q6 q8 q4) hn (@Iff.mp _ _
                                                                                  (Tropic.Step.inv_good q6 q4 q11 rfl true true) (@Tropic.Step.of_zero q6 q11 _ q34))
                                                                                have q43 := Tropic.spot_intro q6 q14 11 (q12 - EmbedStd.up c) 15 rfl rfl
                                                                                have q44 := Tropic.spot_intro q6 q14 13 (EmbedStd.up c) 15 rfl rfl
                                                                                have q45 := Tropic.Lin.radd _ _ _ _ q43 _ _ q44 _ _ (Tropic.spot_intro q6 q14 10 q12 15 rfl rfl) (Tropic.Op.subRow q6 q12 (EmbedStd.up c))
                                                                                have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 14 _ 15 rfl rfl) _ _ q44 q13 _
                                                                                  (@Tropic.spot_intro q6 q14 12 q13 15 rfl rfl) (@Tropic.Op.subRow q6 q13 _)))
                                                                                have q78 := @Iff.mp _ (Tropic.Good q6 true true q10) (Tropic.Op.leSub q6 q3 q7) le
                                                                                have q79 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q14 3 q10 15 rfl rfl) q78
                                                                                have q91 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) 1))) 15 rfl rfl
                                                                                have q93 := fun (q1 : ¬Grow 2 q3 q4) => have q75 := (fun (q24 : Tropic.Promo q6 true q3 x) => have q33 := (Tropic.Step.cmp_link _ q22 _ _
                                                                                  (Tropic.Step.promo_cmp _ _ _ _ q24) (Tropic.Step.cmp_z q6 q22 q3 q4 q1) :); have q37 := (Tropic.Step.prod_nz _ x _ q12 (Tropic.Op.divRow q6 x q4) q33 q36 :);
                                                                                  have q38 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q14 6 x 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 9 q11 15 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q6 q14 10 q12 15 rfl rfl) (Tropic.Op.divRow q6 x q4) q37 :); have q39 := (Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q38) :);
                                                                                  have q40 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q32) _ q39 :); have q41 := (Tropic.Mag.plus _ _ _ _
                                                                                  (Tropic.Mag.ofUnit _ _ q22 _ q31) _ q40 :); have q52 := (fun (q47 : Tropic.Promo q6 true q12 (q12 - EmbedStd.up c)) =>
                                                                                  have q48 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q37 :); have q49 := (Tropic.Mag.strong _ _ q22 _ _ _ q43 _ _ q30 (@Iff.mp _ _
                                                                                  (@Iff.refl _) hx) q48 :); have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q6 q14 q22 _ (@Tropic.Mag.weak q6 q14 q22 q22 q3 _
                                                                                  (Tropic.spot_intro q6 q14 4 q3 15 rfl rfl) x _ (Tropic.spot_intro q6 q14 6 x 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q24)
                                                                                  (Tropic.Step.cmp_z q6 q22 q3 q4 q1) (@Tropic.Mag.rootMark q6 q22)) _ (@Tropic.Mag.weak q6 q14 q22 q22 q12 _
                                                                                  (Tropic.spot_intro q6 q14 10 q12 15 rfl rfl) _ _ q43 (Tropic.Step.promo_cmp _ _ _ _ q47) q37 (@Tropic.Mag.rootMark q6 q22))) :);
                                                                                  have q51 := (Tropic.Mag.forceOut _ _ _ q22 _ _ (Tropic.spot_intro q6 q14 7 q4 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q3 15 rfl rfl) q1 q29 _
                                                                                  (Tropic.Mag.plus _ _ _ _ q41 _ q50) (@Tropic.checked q6 q14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.plus _ _ _ _ _
                                                                                  (Tropic.Lin.ofZero _ _ true q12 _ q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q52) :); have q59 := (fun
                                                                                  (q54 : Tropic.Promo q6 true q12 q13) => have q55 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q37 :);
                                                                                  have q56 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q6 q14 12 q13 15 rfl rfl) _ _ q30 this q55 (Tropic.Mag.rootMark q6 q22) :);
                                                                                  have q57 := (Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.plus q6 q14 q22 _ (@Tropic.Mag.weak q6 q14 q22 q22 q3 _ (Tropic.spot_intro q6 q14 4 q3 15 rfl rfl) x _
                                                                                  (Tropic.spot_intro q6 q14 6 x 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q24) (Tropic.Step.cmp_z q6 q22 q3 q4 q1) (Tropic.Mag.rootMark q6 q22)) _
                                                                                  (@Tropic.Mag.weak q6 q14 q22 q22 q12 _ (Tropic.spot_intro q6 q14 10 q12 15 rfl rfl) q13 _ (Tropic.spot_intro q6 q14 12 q13 15 rfl rfl)
                                                                                  (Tropic.Step.promo_cmp _ _ _ _ q54) q37 (Tropic.Mag.rootMark q6 q22))) :); have q58 := (Tropic.Mag.forceOut _ _ _ q22 _ _
                                                                                  (Tropic.spot_intro q6 q14 7 q4 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q3 15 rfl rfl) q1 q29 _ (Tropic.Mag.plus _ _ _ _ q41 _ q57)
                                                                                  (@Tropic.checked q6 q14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                  (Tropic.spot_intro q6 q14 12 q13 15 rfl rfl) q59 :); have q65 := (fun (q63 : ¬Tropic.Good q6 true false x) => Tropic.Step.promo_sign _ _ _ _ q24
                                                                                  (Tropic.Step.sign_cover _ _ q63) :); have q66 := (Tropic.Step.prod_sign q6 x q11 q12 (Tropic.Op.divRow q6 x q4) false false (Classical.byContradiction q65)
                                                                                  (@Iff.mpr _ _ (@Tropic.Step.inv_good q6 q4 q11 rfl _ _) (@trop_hnatCast n)) :); have q68 := (fun (q62 : Tropic.Good q6 true true q12) =>
                                                                                  Tropic.Step.prod_nz _ x _ _ (Tropic.Op.divRow q6 x q4) q33 q36 (Tropic.Step.sign_zero _ _ q66 q62) :); have q70 := (fun (q42 : ¬Tropic.Promo q6 false q12
                                                                                  (q13 - EmbedStd.up c)) => have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q60 (Tropic.Pack.spot (Nat.pow 15 14))
                                                                                  (@Tropic.Lin.ofNotPromo q6 q14 q12 _ _ _ (@Tropic.spot_intro q6 q14 14 _ 15 rfl rfl) q42) :); (Tropic.Lin.finish q6 q14 true q12 true (Tropic.Pack.spot
                                                                                  (Nat.pow 15 10)) (Tropic.spot_intro q6 q14 10 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 15 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))
                                                                                  (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q61) 0 (@Tropic.checked q6 q14 _ 15 rfl rfl) q68 :) :);
                                                                                  have q71 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70) :); have q72 := (Tropic.Mag.strong _ _ q22 _ _ _
                                                                                  (@Tropic.spot_intro q6 q14 14 _ 15 rfl rfl) _ _ q30 (@Iff.mp _ _ (@Iff.refl _) hm) (Tropic.Step.cmp_link _ q22 _ _ q71 q37) :);
                                                                                  have q73 := (Tropic.Mag.plus _ _ _ _ q72 _ (@Tropic.Mag.plus q6 q14 q22 _ (@Tropic.Mag.weak q6 q14 q22 q22 q3 _ (Tropic.spot_intro q6 q14 4 q3 15 rfl rfl) x _
                                                                                  (Tropic.spot_intro q6 q14 6 x 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q24) (Tropic.Step.cmp_z q6 q22 q3 q4 q1) (Tropic.Mag.rootMark q6 q22)) _
                                                                                  (@Tropic.Mag.weak q6 q14 q22 q22 q12 _ (Tropic.spot_intro q6 q14 10 q12 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 14 _ 15 rfl rfl) q71 q37
                                                                                  (Tropic.Mag.rootMark q6 q22))) :); have q74 := (Tropic.Mag.forceOut _ _ _ q22 _ _ (Tropic.spot_intro q6 q14 7 q4 15 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q6 q14 4 q3 15 rfl rfl) q1 q29 _ (Tropic.Mag.plus _ _ _ _ q41 _ q73) (@Tropic.checked q6 q14 _ 15 rfl rfl) :);
                                                                                  (Tropic.Mag.finish _ _ q74 :) :); have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 6 x 15 rfl rfl) q75 :);
                                                                                  have q77 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q76 :); have q84 := (fun
                                                                                  (q82 : Tropic.Good q6 true true q3) => Tropic.Step.cmp_z q6 q22 q3 q4 q1 (Tropic.Step.sign_zero q6 q3 qi2 q82) :); have q86 := (fun
                                                                                  (q21 : ¬Tropic.Cmp q6 q22 q3 (Tropic.Op.sub q6 q7 x)) => have q80 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                  (@Tropic.spot_intro q6 q14 5 _ 15 rfl rfl) q21 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q80
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q79 :); (Tropic.Lin.finish q6 q14 true q3 true (Tropic.Pack.spot (Nat.pow 15 4))
                                                                                  (Tropic.spot_intro q6 q14 4 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))
                                                                                  (Tropic.Lin.plus _ _ _ _ _ q77 _ q81) 0 (@Tropic.checked q6 q14 _ 15 rfl rfl) q84 :) :); have q87 := (Tropic.Step.cmp_link _ _ _ _
                                                                                  (Classical.byContradiction q86) (Tropic.Step.cmp_z q6 q22 q3 q4 q1) :); have q88 := (Tropic.Step.of_zero _ q9 true (Tropic.Op.maxComp q6 x q8 q87) :);
                                                                                  have q89 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q14 0 q9 15 rfl rfl) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 15 0))) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q79 :);
                                                                                  (Tropic.Lin.finish q6 q14 true q3 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q6 q14 4 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2)))
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q90) 0 q91 q84 :)
                                                                                exact Classical.byContradiction q93)⟩
  exact ⟨hg, (hg.hasSt.le hm).mpr (.of_le (div_le_div_of_nonneg_right le hn.le))⟩

private theorem add_aux (h : A.Good n) (k : B.Good n) :
    (A+B).Good n ∧ (A+B).cost n ≤ max (A.cost n) (B.cost n) := by
  apply (A.bdd_logHouse.add B.bdd_logHouse).good (h.supp.add k.supp) (h.integral.add k.integral)
  · rw [add_div, ←max_div_div_right (cast_nonneg n)]
    have hn := Fits.large S (n := n)
    simpa using (h.hasSt.max k.hasSt).add (st_div_of_small hn hn)
  · exact h.cost_nonneg.trans (le_max_left ..)

private theorem mul_aux (h : A.Good n) (k : B.Good n) :
    (A*B).Good n ∧ (A*B).cost n ≤ A.cost n + B.cost n := by
  obtain ⟨s, hs⟩ := h.supp.finset
  apply (A.bdd_logHouse.mul B.bdd_logHouse hs).good (h.supp.mul k.supp) (h.integral.mul k.integral)
  · simp only [add_div]
    have hn := Fits.large S (n := n)
    simpa using ((h.hasSt.add k.hasSt).add (st_std_div hn (s.card : ℝ))).add
      (st_div_of_small hn Fits.small)
  · exact add_nonneg h.cost_nonneg k.cost_nonneg

theorem Good.add (h : A.Good n) (k : B.Good n) : (A+B).Good n := (add_aux h k).1

theorem Good.cost_add_le (h : A.Good n) (k : B.Good n) :
    (A+B).cost n ≤ max (A.cost n) (B.cost n) := (add_aux h k).2

theorem Good.mul (h : A.Good n) (k : B.Good n) : (A*B).Good n := (mul_aux h k).1

theorem Good.cost_mul_le (h : A.Good n) (k : B.Good n) :
    (A*B).cost n ≤ A.cost n + B.cost n := (mul_aux h k).2

theorem Good.sub (h : A.Good n) (k : B.Good n) : (A-B).Good n := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Good.cost_sub_le (h : A.Good n) (k : B.Good n) :
    (A-B).cost n ≤ max (A.cost n) (B.cost n) := by
  simpa [sub_eq_add_neg] using h.cost_add_le k.neg

variable {ι : Type*} {s : Finset ι} {f : ι → Op S K G}

theorem good_sum (h : ∀ i ∈ s, (f i).Good n) : (∑ i ∈ s, f i).Good n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem cost_sum_le {c : ℝ} (h : ∀ i ∈ s, (f i).Good n) (hc : 0 ≤ c)
    (k : ∀ i ∈ s, (f i).cost n ≤ c) : (∑ i ∈ s, f i).cost n ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h k
    exact (h.1.cost_add_le (good_sum h.2)).trans (max_le k.1 (ih h.2 k.2))

end OAI.NumberTheory.ShaFiniteness.Op
