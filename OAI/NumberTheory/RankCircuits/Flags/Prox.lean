-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Tariff
public import OAI.NumberTheory.RankCircuits.Flags.Covered
public import OAI.NumberTheory.RankCircuits.Rich.Box

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Dynamo Tally
set_option synthInstance.maxSize 1024

variable {g : Scale} {A : Arena g} {V : A.Obj}

/-- Box optimizer property in families. Wrapper around BoxStock,
like HX.Compact is a wrapper around FullStock. -/
class BoxCompact (A : Arena g) : Prop extends BoxStock A where

theorem detectable_pt {I : NSA.Obj} (v : I → A.Obj) (lv : Legal v) :
    Detectable g (fun i => (v i).Pt) :=
  ⟨fun _ => Pt.d, by exact fun I_1 => plot_fun fun J r x a => Plot.app (Pt.legal_d J) (Plot.app (lv J) ‹Plot x›), fun _ => Pt.d_eq_zero⟩

theorem Pt.bounded_pin {I : NSA.Obj} [Testable I]
    {v : I → A.Obj} {X : ∀ i, Pin → (v i).Pt}
    (lv : Legal v) (lX : Legal X) :
    ∃ b, 0 ≤ b ∧ ∀ i j, (X i j).box b := by
  have h j := Pt.bounded (x := fun i => X i j) lv (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (lX J) ‹Plot x›) (legal_auto j J))
  obtain ⟨a,p,h₁⟩ := h .a
  obtain ⟨b,_,h₂⟩ := h .b
  obtain ⟨c,_,h₃⟩ := h .c
  refine ⟨max a (max b c), by (set_option backward.isDefEq.respectTransparency false in
                               have q3 := @Scale.instIsStrictOrderedRingR g
                               have q4 := @Cash.Rules.max_rule (Scale.R g) ({ f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }) a (max b c)
                               have q7 := fun (q1 : ¬0 ≤ max a (max b c)) => have q2 : ((max a (max b c)) : (Scale.R g)) < 0 := ((not_le.mp q1) :); have q5 : (a : (Scale.R g)) ≤ (max a (max b c)) := ((And.left q4) :);
                                 (lt_irrefl _ (by linear_combination p + q2 + q5 : (0 : (Scale.R g)) < 0) :)
                               exact Classical.byContradiction q7), fun i j => ?_⟩
  cases j
  · exact (h₁ _).mono (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Scale.instIsStrictOrderedRingR g
                           have q3 := @Cash.Rules.max_rule (Scale.R g) ({ f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }) a (max b c)
                           have q7 := fun (q1 : ¬a ≤ max a (max b c)) => have q4 : (a : (Scale.R g)) ≤ (max a (max b c)) := ((And.left q3) :); have q5 : ((max a (max b c)) : (Scale.R g)) < a := ((not_le.mp q1) :);
                             (lt_irrefl _ (by linear_combination q4 + q5 : (0 : (Scale.R g)) < 0) :)
                           exact Classical.byContradiction q7))
  · exact (h₂ _).mono (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Scale.instIsStrictOrderedRingR g
                           have q3 := @Cash.Rules.max_rule (Scale.R g) ({ f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }) a (max b c)
                           have q6 := @Cash.Rules.max_rule (Scale.R g) ({ f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }) b c
                           have q9 := fun (q1 : ¬b ≤ max a (max b c)) => have q4 : ((max b c) : (Scale.R g)) ≤ (max a (max b c)) := ((And.left (And.right q3)) :); have q5 : ((max a (max b c)) : (Scale.R g)) < b := ((not_le.mp q1) :);
                             have q7 : (b : (Scale.R g)) ≤ (max b c) := ((And.left q6) :); (lt_irrefl _ (by linear_combination q4 + q5 + q7 : (0 : (Scale.R g)) < 0) :)
                           exact Classical.byContradiction q9))
  · exact (h₃ _).mono (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Scale.instIsStrictOrderedRingR g
                           have q3 := @Cash.Rules.max_rule (Scale.R g) ({ f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }) a (max b c)
                           have q6 := @Cash.Rules.max_rule (Scale.R g) ({ f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }) b c
                           have q9 := fun (q1 : ¬c ≤ max a (max b c)) => have q4 : ((max b c) : (Scale.R g)) ≤ (max a (max b c)) := ((And.left (And.right q3)) :); have q5 : ((max a (max b c)) : (Scale.R g)) < c := ((not_le.mp q1) :);
                             have q7 : (c : (Scale.R g)) ≤ (max b c) := ((And.left (And.right q6)) :); (lt_irrefl _ (by linear_combination q4 + q5 + q7 : (0 : (Scale.R g)) < 0) :)
                           exact Classical.byContradiction q9))

set_option maxHeartbeats 4000000 in
theorem twoway_E {I : NSA.Obj} {w : I → Weights}
    {f : I → Pin → g.R} (hw : IsInternal w) (hf : ∀ j, TwoWay (fun i => f i j)) :
    TwoWay (fun i => (w i).E (f i)) := by
  have a i : g.Mod (w i).a := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := Weights.a (w i)
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  let q6 := Tropic.Step.one q5
                                  have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                  let q10 := q2 + Weights.b (w i) + Weights.c (w i)
                                  let q11 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Weights.b (w i))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                    q2 + Weights.b (w i)) fun h => Weights.c (w i)) (Tropic.fork q5 5 (fun h => q10) fun h => Tropic.Op.sub q5 q10 q6)) }
                                  have q12 := Tropic.spot_intro q5 q11 3 (q2 + Weights.b (w i)) 15 rfl rfl
                                  have q13 := Tropic.spot_intro q5 q11 4 (Weights.c (w i)) 15 rfl rfl
                                  have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ (Tropic.spot_intro q5 q11 5 q10 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q10)
                                  have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q11 6 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 q10 15 rfl rfl) (Tropic.Op.subRow q5 q10 q6)
                                  have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                  have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 15 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 _ 3 _ 15 rfl rfl) rfl)) _ q16
                                  have q20 := Tropic.spot_intro q5 q11 2 (Weights.b (w i)) 15 rfl rfl
                                  have q21 := Tropic.Lin.ofGood _ _ true q2 false _ _ q20 (And.left (And.right (Weights.spec (w i))))
                                  have q22 := Tropic.Lin.ofGood _ _ true q2 false _ _ q13 (@And.left _ _ (@And.right _ _ (And.right (Weights.spec (w i)))))
                                  have q23 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q10 q6) (@And.right _ _ (@And.right _ _ (And.right (Weights.spec (w i))))))
                                  have q24 := Tropic.spot_intro q5 q11 6 (Tropic.Op.sub q5 q10 q6) 15 rfl rfl
                                  have q25 := Tropic.Lin.plus q5 q11 true q2 (Tropic.Pack.spot (Nat.pow 15 4)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q24 q23)
                                  have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q21 _ q25
                                  have q33 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                  have q35 := fun (q1 : ¬Scale.Mod g q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ (Weights.spec (w i))) q27 :); (Tropic.Step.cmp_z q5
                                    (Scale.v g) q2 q6 q1 q28 :) :); have q31 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q18 := (Tropic.Lin.ofSmall q5 q11 true q2 true q6 (Tropic.Pack.spot (Nat.pow 15 0))
                                    (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) q9 :); have q19 := (@Tropic.Lin.plus.{0} q5 q11 true q2 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                                    (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                    (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true q2 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q18 :); (Tropic.Lin.finish q5 q11 true q2 true
                                    (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
                                    (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q26) 0 (@Tropic.checked q5 q11 _ 15 rfl rfl) q29 :) :);
                                    have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q5
                                    (Scale.v g) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) _ _
                                    (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) q1 q8 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                                  exact Classical.byContradiction q35)
  have b i : g.Mod (w i).b := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := Weights.b (w i)
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  let q6 := Tropic.Step.one q5
                                  have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                  let q10 := Weights.a (w i) + q2 + Weights.c (w i)
                                  let q11 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Weights.a (w i))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                    Weights.a (w i) + q2) fun h => Weights.c (w i)) (Tropic.fork q5 5 (fun h => q10) fun h => Tropic.Op.sub q5 q10 q6)) }
                                  have q12 := Tropic.spot_intro q5 q11 3 (Weights.a (w i) + q2) 15 rfl rfl
                                  have q13 := Tropic.spot_intro q5 q11 4 (Weights.c (w i)) 15 rfl rfl
                                  have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ (Tropic.spot_intro q5 q11 5 q10 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q10)
                                  have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q11 6 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 q10 15 rfl rfl) (Tropic.Op.subRow q5 q10 q6)
                                  have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                  have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 15 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 _ 3 _ 15 rfl rfl) rfl)) _ q16
                                  have q20 := Tropic.spot_intro q5 q11 2 (Weights.a (w i)) 15 rfl rfl
                                  have q21 := Tropic.Lin.ofGood _ _ true q2 false _ _ q20 (And.left (Weights.spec (w i)))
                                  have q22 := Tropic.Lin.ofGood _ _ true q2 false _ _ q13 (@And.left _ _ (@And.right _ _ (@And.right _ _ (Weights.spec (w i)))))
                                  have q23 := @Iff.mp (q10 = 1) (Tropic.Good q5 false false (Tropic.Op.sub q5 q10 q6)) (Tropic.Op.eqSub q5 q10 q6) (@And.right _ _ (@And.right _ _ (@And.right _ _ (Weights.spec (w i)))))
                                  have q24 := Tropic.spot_intro q5 q11 6 (Tropic.Op.sub q5 q10 q6) 15 rfl rfl
                                  have q25 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q24 (Tropic.Step.of_zero _ _ true q23)
                                  have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q25
                                  have q27 := Tropic.Lin.plus q5 q11 true q2 (Tropic.Pack.spot (Nat.pow 15 2)) q21 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q26
                                  have q34 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                  have q36 := fun (q1 : ¬Scale.Mod g q2) => have q30 := (fun (q28 : Tropic.Good q5 true true q2) => have q29 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ (@And.right _ _ (Weights.spec (w i)))) q28 :);
                                    (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1 q29 :) :); have q32 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q18 := (Tropic.Lin.ofSmall q5 q11 true q2 true q6 (Tropic.Pack.spot
                                    (Nat.pow 15 0)) (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) q9 :); have q19 := (@Tropic.Lin.plus.{0} q5 q11 true q2 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
                                    (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true q2 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q18 :);
                                    (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q27) 0
                                    (@Tropic.checked q5 q11 _ 15 rfl rfl) q30 :) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl)
                                    (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) q1 q8 _ q33 q34 :); (Tropic.Mag.finish _ _ q35 :)
                                  exact Classical.byContradiction q36)
  have c i : g.Mod (w i).c := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := Weights.c (w i)
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  let q6 := Tropic.Step.one q5
                                  have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                  let q10 := Weights.a (w i) + Weights.b (w i) + q2
                                  let q11 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Weights.a (w i))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                    Weights.b (w i)) fun h => Weights.a (w i) + Weights.b (w i)) (Tropic.fork q5 5 (fun h => q10) fun h => Tropic.Op.sub q5 q10 q6)) }
                                  have q12 := Tropic.spot_intro q5 q11 4 (Weights.a (w i) + Weights.b (w i)) 15 rfl rfl
                                  have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 q10 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q10)
                                  have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q11 6 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 q10 15 rfl rfl) (Tropic.Op.subRow q5 q10 q6)
                                  have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                  have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 15 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) rfl)) _ q15
                                  have q19 := Tropic.spot_intro q5 q11 2 (Weights.a (w i)) 15 rfl rfl
                                  have q20 := Tropic.Lin.ofGood _ _ true q2 false _ _ q19 (And.left (Weights.spec (w i)))
                                  have q21 := Tropic.spot_intro q5 q11 3 (Weights.b (w i)) 15 rfl rfl
                                  have q22 := Tropic.Lin.ofGood _ _ true q2 false _ _ q21 (And.left (And.right (Weights.spec (w i))))
                                  have q23 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q10 q6) (@And.right _ _ (@And.right _ _ (And.right (Weights.spec (w i))))))
                                  have q24 := Tropic.spot_intro q5 q11 6 (Tropic.Op.sub q5 q10 q6) 15 rfl rfl
                                  have q25 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q24 q23)
                                  have q26 := Tropic.Lin.plus q5 q11 true q2 (Tropic.Pack.spot (Nat.pow 15 2)) q20 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q25
                                  have q33 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                  have q35 := fun (q1 : ¬Scale.Mod g q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ (@And.right _ _ (And.right (Weights.spec
                                    (w i))))) q27 :); (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1 q28 :) :); have q31 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q17 := (Tropic.Lin.ofSmall q5 q11 true q2 true q6
                                    (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) q9 :); have q18 := (@Tropic.Lin.plus.{0} q5 q11 true q2 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                    (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true q2 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q17 :);
                                    (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q26) 0
                                    (@Tropic.checked q5 q11 _ 15 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl)
                                    (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) q1 q8 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                                  exact Classical.byContradiction q35)
  have fa := hf .a
  have fb := hf .b
  have fc := hf .c
  unfold Weights.E; (set_option backward.isDefEq.respectTransparency false in
                     have q3 := @isInternal_const I (fixed (Option Unit)) Transfer.Prog.empty
                     have q4 := RichMeta.internal_push _ (fun ρ => Distribution) q3 (IsInternal.boxed hw)
                     have q5 := @RichMeta.boxed_read _ _ _ _ _ _ (fun (q2 : Obj.El I) => Weights.a._proof_1 (w q2)) q4
                     have q6 := @Boxed.internal _ _ (fun i => Weights.a (w i)) q5
                     have q7 := RichRules.mul_twoway_left (Global.res (fun (q1 : Obj.El I) => a q1) q6) fa
                     have q10 := @RichMeta.boxed_read _ _ _ _ _ _ (fun (q9 : Obj.El I) => Weights.b._proof_1 (w q9)) q4
                     have q11 := @Boxed.internal _ _ (fun i => Weights.b (w i)) q10
                     have q12 := RichRules.mul_twoway_left (Global.res (fun (q8 : Obj.El I) => b q8) q11) fb
                     have q15 := fun (q14 : Obj.El I) => Weights.c._proof_1 (w q14)
                     have q16 := @Boxed.internal _ _ (fun i => Weights.c (w i)) (@RichMeta.boxed_read _ _ _ _ _ _ q15 q4)
                     have q17 := RichRules.mul_twoway_left (Global.res (fun (q13 : Obj.El I) => c q13) q16) fc
                     exact TwoWay.add (TwoWay.add q7 q12) q17)

theorem twoway_fid {I : NSA.Obj.{3}} {v : I → A.Obj} {w : I → Weights}
    {x : ∀ i, Pin → (v i).Pt} {y : ∀ i, (v i).Pt}
    (hw : IsInternal w) (hx : ∀ j, Richly (fun i => x i j)) (hy : Richly y) :
    TwoWay (fun i => fid (w i) (x i) (y i)) := by unfold fid; (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := twoway_E hw (fun (q1 : Pin) => Pt.twoway_d_sq hy (hx q1))
                                                               exact RichRules.div_twoway (@Global.const g I ((2)⁻¹)) q2)

theorem fid_clip (w : Weights) (X : Pin → V.Pt) (Y : V.Pt)
    {a : g.R} (h : ∀ i, (X i).box a) :
    fid w X (Y.clip a) ≤ fid w X Y := by
  unfold fid; (suffices q0 : ∀ (i : Pin), @LE.le (Scale.R g) _ (@HDiv.hDiv (Scale.R g) (Scale.R g) (Scale.R g) _ (Pt.d (Pt.clip Y a) (X i) ^ 2) (@OfNat.ofNat (Scale.R g) (nat_lit 2) (@instOfNatAtLeastTwo (Scale.R g)
                 (nat_lit 2) _ fid._proof_1))) (@HDiv.hDiv (Scale.R g) (Scale.R g) (Scale.R g) _ (Pt.d Y (X i) ^ 2) (@OfNat.ofNat (Scale.R g) (nat_lit 2) (@instOfNatAtLeastTwo (Scale.R g) (nat_lit 2) _ fid._proof_1))) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  exact @Sums.pointwise _ _ _ _ _ _ false (Weights.instAscendRPinELeFalse w) _ _ _ _ (@Sums.div _ _ _ _ _ _ _ _ (@Sums.self _ _ _ _ _ _ True.intro)) (@Sums.div _ _ _ _ _ _ _ _
                    (@Sums.self _ _ _ _ _ _ True.intro)) True.intro q0)); intro i
  have d := Y.d_clip (X i) a
  rw [(h i).clip] at d
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Pt.d (Pt.clip Y a) (X i)
   let q3 := Pt.d Y (X i)
   have q4 := @Scale.instIsStrictOrderedRingR g
   let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   let q6 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q7 := @Cash.Proof.cLeaf (Scale.R g) q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) q7
   have q9 := @Cash.Proof.ajs (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) q8 q9
   have q11 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q10 d
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q13 := @Cash.Proof.azr (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) q12 q13
   have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (@Pt.d_nonneg g A V Y (X i))
   have q16 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q5 q6)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 rfl
   let q20 := Cash.Proof.pre q3 1 q6
   let q21 := Cash.Proof.pre q3 2 Cash.Proof.eps
   have q22 := @Cash.Proof.ajs (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
   have q23 := Cash.Proof.hmul _ _ _ _ _ q11 q15 (Cash.Proof.mulL _ _ _ _ _ _ q19 q17 q22)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps) rfl
   have q25 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R g) q5 2) q24
   have q26 := @Cash.Proof.epsR (Scale.R g) q5 (Cash.Proof.pre q2 2 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q26 rfl
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.powDouble _ _ q2 1 _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom (Scale.R g) q5 q2)) (@Cash.Proof.mLeaf _ _ q6 q6 _ _ _ _ (@Cash.Proof.preB _ _ q2 _ _ _ 1 1
     (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)) rfl)) q25 q27
   have q29 := Eq.trans (@Cash.Rules.div_rule (Scale.R g) q5 (q2 ^ 2) 2) q28
   have q30 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q5 q21) rfl
   have q32 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q30 q17) q25 q31
   have q33 := Eq.trans (@Cash.Rules.div_rule (Scale.R g) q5 (q3 ^ 2) 2) q32
   have q34 := @Cash.Proof.cLeaf (Scale.R g) q5 q21 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q35 := Cash.Proof.normSub _ _ _ _ _ q29 (Cash.Proof.normNeg _ _ _ q33 q34) (@Cash.Proof.aj _ _ _ _)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q21) rfl
   have q39 := Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@Cash.Proof.aj _ _ _ _)
   have q41 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
   have q43 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q5 q6)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   have q45 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
   have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) q12 (@Cash.Proof.azr _ _ _)) (@Pt.d_nonneg g A V (Pt.clip Y a) (X i))
   have q47 := Cash.Proof.hmul _ _ _ _ _ q11 q46 (Cash.Proof.mulL _ _ _ _ _ _ q42 q44 q45)
   have q50 := fun (q1 : ¬q2 ^ 2 / 2 ≤ q3 ^ 2 / 2) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (@Cash.Proof.negLE _ _ _ _ q1) :); have q40 := (Cash.Proof.hmul _ _ _ _ _ q36 (@Cash.Proof.hpos (Scale.R g) q5
     (⟨2, 0, 0⟩) rfl) q39 :); have q48 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q40 q47 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.aj _ _ _ _)) :); have q49 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q23 q48 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q21 _ _ rfl) (@Cash.Proof.cLeaf _ _ q20 _ _ rfl) (@Cash.Proof.azl
     (Scale.R g) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q49 :)
   exact Classical.byContradiction q50)

namespace Loss
variable [A.BoxCompact]

private theorem exists_prox_many {I : NSA.Obj} [Testable I]
    (v : I → A.Obj) (l : ∀ i, Loss (v i)) (w : I → Weights)
    (x : ∀ i, Pin → (v i).Pt)
    (lv : Legal v) (ll : Legal l) (lw : Legal w) (lx : Legal x) :
    ∃ y : ∀ i, (v i).Pt, Legal y ∧
      ∀ i, (l i).tariff.Best (w i) (x i) (y i) (l i (y i)) := by
  obtain ⟨a,p,b⟩ := Pt.bounded_pin lv lx
  obtain ⟨y,ly,k⟩ := (stocked_box v (fun _ => a) lv (by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a J) (fun _ => p)).min
    (fun i Y => l i Y + fid (w i) (x i) Y) (by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                exact fun (q1 : NSA.Obj) (q2 : Obj.El q1 → Obj.El I) (q3 : IsInternal q2) (q4 : (j : Obj.El q1) → { X : A.Pt (v (q2 j)) // Pt.box X a }) (q5 : Richly q4) => have q10 := (fun (q6 : Obj.El q1)
                                                  (q7 : Obj.El q1) (q8 : q2 q6 ≍ q2 q7) => @Eq.ndrec (Obj.El I) (q2 q6) (fun a' => v (q2 q6) ≍ v a') (@HEq.refl A.Obj (v (q2 q6))) (q2 q7) (eq_of_heq q8) :); have q12 := (@Boxed.petit _ _ (fun
                                                  (q11 : Obj.El q1) => qi1) _ (IsInternal.boxed q3) (@Knotted.const q1 NSA.Obj I) :); have q13 := (RichMeta.Knot.plug (OnKernel.all q10) (Petit.knotted q12) :); have q22 := (fun
                                                  (q14 : Probe) => have q20 := (fun (q15 : Probe) (q16 : Obj.El (Arr q15.obj q14.obj)) (q17 : Obj.El q15.obj → Obj.El q1) (q18 : Plot q17) => Plot.app (lv q15) (Plot.app
                                                  (IsInternal.legal q3 q15) q18) :); (@plot_fun q14 (fun i => Obj.El q1) (fun i x => A.Obj) (internalSpace Dyn) A.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => A.lawObj)
                                                  (fun i i_1 => v (q2 i_1)) q20 :) :); have q27 := (fun (q23 : Obj.El q1) (q24 : Obj.El q1) (q25 : q2 q23 ≍ q2 q24) => @Eq.ndrec (Obj.El I) (q2 q23) (fun i' => l (q2 q23) ≍ l i') (@HEq.refl
                                                  (Loss (v (q2 q23))) (l (q2 q23))) (q2 q24) (eq_of_heq q25) :); have q28 := (RichMeta.Knot.plug (OnKernel.all q27) (Petit.knotted q12) :); have q37 := (fun (q29 : Probe) => have q35 := (fun
                                                  (q30 : Probe) (q31 : Obj.El (Arr q30.obj q29.obj)) (q32 : Obj.El q30.obj → Obj.El q1) (q33 : Plot q32) => Plot.app (ll q30) (Plot.app (IsInternal.legal q3 q30) q33) :); (@plot_fun q29
                                                  (fun i => Obj.El q1) (fun i x => Loss (v (q2 x))) (internalSpace Dyn) (space A) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i i_1 => l (q2 i_1)) q35 :) :);
                                                  have q38 := (penalty_toFun (Petit.of_knotted q13 q22) (Petit.of_knotted q28 q37) (Richly.subtype_val q5) :); have q43 := (fun (q39 : Obj.El q1) (q40 : Obj.El q1) (q41 : q2 q39 ≍ q2 q40) =>
                                                  @Eq.ndrec (Obj.El I) (q2 q39) (fun a' => w (q2 q39) ≍ w a') (@HEq.refl Weights (w (q2 q39))) (q2 q40) (eq_of_heq q41) :); have q44 := (RichMeta.Knot.plug (OnKernel.all q43)
                                                  (Petit.knotted q12) :); have q53 := (fun (q45 : Probe) => have q51 := (fun (q46 : Probe) (q47 : Obj.El (Arr q46.obj q45.obj)) (q48 : Obj.El q46.obj → Obj.El q1) (q49 : Plot q48) => Plot.app
                                                  (lw q46) (Plot.app (IsInternal.legal q3 q46) q49) :); (@plot_fun q45 (fun i => Obj.El q1) (fun i x => Weights) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q1)
                                                  (fun i x => instLawElInternalSpaceDyn (fixed Distribution)) (fun i i_1 => w (q2 i_1)) q51 :) :); have q54 := (Petit.boxed (Petit.of_knotted q44 q53) (@Knotted.const q1 NSA.Obj
                                                  (fixed Distribution)) :); have q78 := (fun (q55 : Pin) => have q65 := (fun (q56 : Obj.El q1) (q57 : Obj.El q1) (q58 : q2 q56 ≍ q2 q57) => have q63 := (fun (q59 : Pin) (q60 : Pin)
                                                  (q61 : q59 = q60) => @Eq.ndrec Pin q59 (fun a' => x (q2 q56) q59 ≍ x (q2 q56) a') (@HEq.refl (A.Pt (v (q2 q56))) (x (q2 q56) q59)) q60 q61 :); (@Eq.ndrec (Obj.El I) (q2 q56) (fun i' =>
                                                  ∀ (a a' : Pin), a = a' → x (q2 q56) a ≍ x i' a') q63 (q2 q57) (eq_of_heq q58) q55 q55 (eq_of_heq (@HEq.refl Pin q55)) :) :); have q66 := (RichMeta.Knot.plug (OnKernel.all q65)
                                                  (Petit.knotted q12) :); have q76 := (fun (q67 : Probe) => have q74 := (fun (q68 : Probe) (q69 : Obj.El (Arr q68.obj q67.obj)) (q70 : Obj.El q68.obj → Obj.El q1) (q71 : Plot q70) =>
                                                  have q72 := (Plot.app (lx q68) (Plot.app (IsInternal.legal q3 q68) q71) :); (Plot.app q72 (@legal_auto _ _ _ instAllLegalPin q55 q68) :) :); (@plot_fun q67 (fun i => Obj.El q1) (fun i x =>
                                                  A.Pt (v (q2 x))) (internalSpace Dyn) A.ptSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => A.lawPt (v (q2 x))) (fun i i_1 => x (q2 i_1) q55) q74 :) :); (rich_petit _
                                                  (Petit.of_knotted q13 q22) (Petit.of_knotted q66 q76) :) :); have q79 := (twoway_fid (Boxed.internal q54) q78 (Richly.subtype_val q5) :); (Penalty.add q38 (TwoWay.penalty q79) :)))
  refine ⟨fun i => y i,by exact fun I_1 => plot_fun fun J r x a_1 => plot_val (Plot.app (ly J) ‹Plot x›),fun i => ⟨rfl,?_⟩⟩
  rintro Z _ rfl
  exact (k i ⟨Z.clip a,Z.clip_box p⟩).trans (add_le_add ((l i).clip ..) (fid_clip _ _ _ (b i)))

variable (L : Loss V) (w : Weights) (X : Pin → V.Pt)

theorem exists_prox : ∃ Y, L.tariff.Best w X Y (L Y) :=
  have : Testable ((fixed Unit)) := ⟨by (suffices q0 : Finite Unit from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                            have q2 := @Transfer.tr_std ShelfModel.Stage.first Type Unit
                                            have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Unit) _ (fun i => Unit) q1 q2
                                            have q4 := Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q3
                                            exact Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (fixed Unit)) _ q4) (fun (q5 : ShelfModel.Sample) => q0))); infer_instance, 0, by 
                                                                      (suffices q0 : ∀ (capture : ℕ), Nat.card Unit ≤ capture ^ 0 from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Unit) _ (fun i => Unit)
                                                                            (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Unit) :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (fixed Unit)) _ q4 :);
                                                                            have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (fixed Unit)) _ (fun i => Nat.card Unit) (@Transfer.Prog.models_empty q1) q5 :);
                                                                            have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 q6 q3 :);
                                                                            have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ^ 0) _ _ q7 :); have q10 := (Transfer.finish (underN horizonN (hcard (fixed Unit)) 0) _ q8 (fun
                                                                            (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                                                          exact Transfer.doneClose _ _ q13); intro capture); simp⟩
  let ⟨_,_,h⟩ := exists_prox_many (fun _ : (fixed Unit) => V) (fun _ => L) (fun _ => w)
    (fun _ => X) (by exact fun I => plot_fun fun J r x a => legal_auto V J) (by exact fun I => plot_fun fun J r x a => legal_auto L J) (by exact fun I => plot_fun fun J r x a => legal_auto w J)
      (by exact fun I => plot_fun fun J r x a => legal_auto X J)
  ⟨_,h (std ())⟩

@[irreducible] def prox := (exists_prox L w X).choose

theorem prox_best : L.tariff.Best w X (L.prox w X) (L (L.prox w X)) := by
  rw [prox]; exact (exists_prox L w X).choose_spec

theorem stable : Stable w (L.prox w) := Stable.of_best (L.prox_best w)

theorem gap (Y : V.Pt) :
    L (L.prox w X) + fid w X (L.prox w X) + (L.prox w X).d Y ^ 2/2 ≤ L Y + fid w X Y :=
  (L.prox_best w X).gap rfl

theorem prox_le (Y : V.Pt) :
    L (L.prox w X) + fid w X (L.prox w X) ≤ L Y + fid w X Y :=
  (L.prox_best w X).le rfl

theorem prox_eq (Y : V.Pt)
    (h : L Y + fid w X Y ≤ L (L.prox w X) + fid w X (L.prox w X)) :
    L.prox w X = Y := by
  rw [← Pt.d_eq_zero]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := prox L w X
   let q3 := Pt.d q2 Y
   have q4 := @Scale.instIsStrictOrderedRingR g
   let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   have q6 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (L.toFun q2)) (@Cash.Proof.normAtom (Scale.R g) q5 (fid w X q2)) (@Cash.Proof.ajs _ _ _ _)
   have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (L.toFun Y)) (@Cash.Proof.normAtom (Scale.R g) q5 (fid w X Y)) (@Cash.Proof.aj _ _ _ _)
   let q8 := Cash.Proof.pre (L.toFun Y) 1 Cash.Proof.eps
   have q9 := @Cash.Proof.cLeaf (Scale.R g) q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q10 := Cash.Proof.pre (fid w X Y) 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf (Scale.R g) q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.both _ _ _ _ _ _ _ q9 q11 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   let q13 := Cash.Proof.pre (fid w X q2) 1 Cash.Proof.eps
   let q14 := Cash.Proof.pre (L.toFun q2) 1 Cash.Proof.eps
   have q15 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10))
   have q16 := @Cash.Proof.normSub _ q5 _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q7 q12) q15
   have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 h
   let q19 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q20 := @Cash.Proof.cLeaf (Scale.R g) q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) q20
   let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) q21 (@Cash.Proof.azl (Scale.R g) q5 q22)
   have q24 := fun (q18 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 0) => Cash.Proof.certify _ _ _ _ q23 q18
   have q27 := fun (q25 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero
     (Scale.R g) q5) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q25
   have q29 := @Cash.Proof.cLeaf (Scale.R g) q5 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) (@Cash.Proof.azl
     (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (@Pt.d_nonneg g A V q2 Y)
   have q32 := fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.gt q22) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q28 q30 q29)
   have q34 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
   have q36 := @Cash.Proof.epsR (Scale.R g) q5 (Cash.Proof.pre q3 2 Cash.Proof.eps)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q36 rfl
   have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q40 := Eq.trans (@Cash.Rules.div_rule (Scale.R g) q5 (q3 ^ 2) 2) (@Cash.Proof.normMul _ _ _ _ _ _ _ (@Cash.Proof.powDouble _ _ q3 1 _ _ (@Cash.Proof.normPowOne _ _ q3 _ (@Cash.Proof.normAtom (Scale.R g) q5 q3)) q35)
     (@Cash.Proof.invConst _ _ _ _ _ (@Cash.Proof.normNat _ _ 2) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps) rfl)) q37)
   have q41 := Cash.Proof.normAdd _ _ _ _ _ q6 q40 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q42 := @Cash.Proof.cLeaf (Scale.R g) q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := @Cash.Proof.cLeaf (Scale.R g) q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre q3 2 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q45 := Cash.Proof.both _ _ _ _ _ _ _ q43 q44 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q46 := Cash.Proof.both _ _ _ _ _ _ _ q42 q45 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q47 := Cash.Proof.normSub _ _ _ _ _ q7 (Cash.Proof.normNeg _ _ _ q41 q46) (@Cash.Proof.ajs _ _ _ _)
   have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 (@gap _ _ V qi1 L w X Y)
   let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q50 := Cash.Proof.right1 _ _ _ _ _ q44 (@Cash.Proof.azr (Scale.R g) q5 q49)
   let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q52 := Cash.Proof.right1 _ _ _ _ _ q50 (@Cash.Proof.aj (Scale.R g) q5 q51 q49)
   have q53 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.node q51 q49) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10))
   have q56 := fun (q1 : ¬q3 = 0) => have q33 := (Or.resolve_left (Or.imp q24 q27 (Cash.Proof.neCases _ _ _ q1)) q32 :); have q38 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q33 q33 q35) (@Cash.Proof.hpos
     (Scale.R g) q5 (⟨1, 0, 1⟩) rfl) q37 :); have q54 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q38 q48 (Cash.Proof.right0 _ _ _ _ _ q52 q53) :); have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q17 q54
     (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ q51 q49 _ _ _ q42 q43 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q8 _ _ rfl)
     (@Cash.Proof.cLeaf _ _ q10 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q55 :)
   exact Classical.byContradiction q56)

theorem legal_prox :
    Legal (fun (v : A.Obj) (l : Loss v) (u : Weights) => l.prox u) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → A.Obj), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → Loss (x i)), Plot x_1 → ∀ (x_2 : Obj.El ↑I → Weights), Plot x_2 → ∀ (x_3 : (i : Obj.El ↑I) → Pin → A.Pt (x i)), Plot x_3 → Plot fun i => prox (x_1 i)
    (x_2 i) (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun I v hv l hl u hu x hx => (?_ : Plot fun i => prox (l i) (u i) (x i))
  obtain ⟨y,ly,h⟩ := exists_prox_many v l u x (by exact fun I_1 => Plot.asLegal hv I_1) (by exact fun I_1 => Plot.asLegal hl I_1) (by exact fun I_1 => Plot.asLegal hu I_1) (by exact fun I_1 => Plot.asLegal hx I_1)
  rw [show (fun i => (l i).prox (u i) (x i)) = y from funext (fun i =>
    (((l i).prox_best ..).unique (h i)).1)]
  exact Plot.app (ly I) (plot_id I)

@[simp] theorem prox_const (a : g.R) : L.prox w (fun _ => V.const a) = V.const a :=
  (L.stable w).const _

@[simp] theorem prox_zero : L.prox w (fun _ => 0) = 0 := (L.stable w).zero

theorem map_prox {B : Arena g} [B.BoxCompact] {U : B.Obj} (M : Loss U)
    (i : V.Iso U) (e : ∀ Y, M (i Y) = L Y) :
    i (L.prox w X) = M.prox w (fun j => i (X j)) := by
  symm
  apply prox_eq
  generalize M.prox .. = Z
  obtain ⟨Y,rfl⟩ := i.bijective.2 Z
  simpa [fid,e] using L.prox_le w X Y

theorem commute (i : V.Aut) (e : ∀ Y, L (i Y) = L Y) :
    i (L.prox w X) = L.prox w (fun j => i (X j)) :=
  L.map_prox w X L i e

set_option maxHeartbeats 4000000 in
/-- With no loss and only two inputs: the point on the segment. -/
theorem zero_two (t : ℝˢ) (h) :
    (0 : Loss V).prox (.two t h) X = (X .a).seg (X .b) (g.res t) := by
  have p : 0 ≤ g.res t := by (set_option backward.isDefEq.respectTransparency false in
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.one q4
                              let q7 := Scale.R.val (Scale.res g t)
                              let q12 := Tropic.Step.two q4
                              let q13 := t - q7
                              let q14 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val g 0) q7
                              let q15 := Tropic.Op.sub q4 t q5
                              let q16 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q13) (Tropic.fork q4 1 (fun h => q5) fun h => q14)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7) fun h =>
                                q15) (Tropic.fork q4 5 (fun h => t) fun h => Tropic.Step.zero q4)) }
                              have q18 := @Iff.mp (t ≤ 1) (Tropic.Good q4 true true q15) (Tropic.Op.leSub q4 t q5) (And.right h)
                              have q19 := Tropic.Lin.ofGood _ _ _ t _ _ _ (Tropic.spot_intro q4 q16 4 q15 9 rfl rfl) q18
                              have q33 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q4 q16 5 t 9 rfl rfl) (And.left h)
                              have q44 := Iff.refl (@Not (@Eq (Obj.El (fixed ℝ)) (@Scale.R.val g 0) q7))
                              have q55 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q14 _ (Tropic.spot_intro q4 q16 2 q14 9 rfl rfl) q7 _ (Tropic.spot_intro q4 q16 3 q7 9 rfl rfl) _ _
                                (@Tropic.spot_intro q4 q16 6 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q7)))
                              have q56 := Tropic.spot_intro q4 q16 6 (Tropic.Step.zero q4) 9 rfl rfl
                              have q64 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                              have q66 := fun (q1 : ¬0 ≤ Scale.res g t) => have q9 := (fun (q6 : Tropic.Good q4 false false q7) => have q8 := (@Iff.mpr _ (Tropic.Good q4 true false q7) (@RTrop.le g 0 (Scale.res g t))
                                (Tropic.Step.of_zero q4 q7 false q6) :); (q1 q8 :) :); have q10 := (Tropic.Step.cmp_link q4 (Scale.v g) q7 q5 (@Scale.R.mod g (Scale.res g t)) q9 :); have q29 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v g) t q5) =>
                                have q24 := (fun (q22 : Tropic.Good q4 true true t) => Tropic.Step.cmp_z _ _ _ _ q2 (Tropic.Step.sign_zero q4 t (And.left h) q22) :); have q26 := (fun (q11 : ¬Tropic.Cmp q4 q12 t q5) =>
                                have q17 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q16 1 q5 9 rfl rfl) q11 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) q17
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ t _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 9 rfl rfl) q5 _
                                (@Tropic.spot_intro q4 _ 1 q5 9 rfl rfl) t _ (@Tropic.spot_intro q4 _ 5 t 9 rfl rfl) (@Tropic.Op.subRow q4 t q5))) _ q20 :); (Tropic.Lin.finish q4 q16 true t true (Tropic.Pack.spot (Nat.pow 9 5))
                                (@Tropic.spot_intro q4 _ 5 t 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) q21 0 (@Tropic.checked q4 q16 _ 9 rfl rfl) q24 :) :);
                                have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 5 t 9 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q5 9 rfl rfl) (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q2)
                                (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q5 9 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 t 9 rfl rfl) q2 q10 _ q27
                                (@Tropic.checked q4 q16 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :); have q30 := (Tropic.Op.impApp _ _ (@Scale.res_approx g t) (Classical.byContradiction q29) :); have q31 := (@Iff.mp _ (¬Tropic.Cmp q4
                                (Scale.v g) q5 q13) (@Iff.refl _) q30 :); have q39 := (fun (q37 : Tropic.Good q4 true false q7) => q1 (@Iff.mpr _ _ (@RTrop.le g 0 (Scale.res g t)) q37) :); have q41 := (fun
                                (q32 : ¬Tropic.Promo q4 true q7 q13) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q13 9 rfl rfl) q32 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                (Nat.pow 9 5)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ q7 _ (@Tropic.Lin.radd q4 q16 q13 _
                                (@Tropic.spot_intro q4 q16 0 q13 9 rfl rfl) q7 _ (Tropic.spot_intro q4 q16 3 q7 9 rfl rfl) t _ (Tropic.spot_intro q4 q16 5 t 9 rfl rfl) (@Tropic.Op.subRow q4 t q7))) _ q35 :);
                                (Tropic.Lin.finish q4 q16 true q7 false (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q4 q16 3 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q36 0
                                (@Tropic.checked q4 q16 _ 9 rfl rfl) q39 :) :); have q42 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41) :); have q48 := (fun (q45 : @Eq (Obj.El (fixed ℝ)) (@Scale.R.val g 0) q7) =>
                                have q46 := (Tropic.Step.of_zero q4 q7 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q7) q45) :); have q47 := (@Iff.mpr _ (Tropic.Good q4 true false q7) (@RTrop.le g 0 (Scale.res g t)) q46 :); (q1 q47 :) :);
                                have q49 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 (Scale.res g t)) (Iff.mpr q44 q48) :); have q51 := (fun (q43 : ¬Tropic.Cmp q4 (Scale.v g) q5 q14) => @Iff.mp _ (¬¬Growth.Grow (Scale.v g) 1 q14)
                                (@Iff.refl _) q49 (@Iff.mpr _ _ (@Iff.refl _) q43) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q14 9 rfl rfl)
                                (Classical.byContradiction q51) q10 (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q53 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q4 q16 3 q7 9 rfl rfl) _ _
                                (Tropic.spot_intro q4 q16 0 q13 9 rfl rfl) q42 q9 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q10 :); have q61 := (fun
                                (q54 : ¬Tropic.Cmp q4 q12 q14 q7) => have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q16 3 q7 9 rfl rfl) q54 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Lin.ofGood _ _ false q14 true _ _ q56 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q57 :); (Tropic.Lin.finish q4 q16 false q14 true (Tropic.Pack.spot (Nat.pow 9 2))
                                (Tropic.spot_intro q4 q16 2 q14 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 9 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q58) 0
                                (@Tropic.checked q4 q16 _ 9 rfl rfl) q59 :) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q14 9 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q7 9 rfl rfl)
                                (Classical.byContradiction q61) q59 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q63 := (Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q53 _ q62) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (Tropic.spot_intro q4 q16 0 q13 9 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q5 9 rfl rfl) q31 (Tropic.Step.cmp_link _ q12 _ _ q42 q9) _ q63 q64 :); (Tropic.Mag.finish _ _ q65 :)
                              exact Classical.byContradiction q66)
  have q : g.res t ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              let q4 := Tropic.Step.one q3
                              let q5 := Scale.R.val (Scale.res g t)
                              let q6 := Tropic.Op.sub q3 q5 q4
                              let q7 := t - q5
                              let q8 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q4) fun h => q5)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 t q4)
                                (Tropic.fork q3 4 (fun h => t) fun h => q7)) }
                              have q9 := Tropic.spot_intro q3 q8 3 (Tropic.Op.sub q3 t q4) 13 rfl rfl
                              have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 1 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 t 13 rfl rfl) (Tropic.Op.subRow q3 t q4)
                              have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 5 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 t 13 rfl rfl) (Tropic.Op.subRow q3 t q5)
                              have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
                              have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 13 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
                              have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q12
                              have q15 := @Iff.mp (t ≤ 1) (Tropic.Good q3 true true (Tropic.Op.sub q3 t q4)) (Tropic.Op.leSub q3 t q4) (And.right h)
                              have q22 := fun (q20 : Tropic.Good q3 false false q4) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
                              let q24 := Tropic.Step.two q3
                              have q31 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 13 4))) 1))) 13 rfl rfl
                              have q50 := Iff.refl (@Not (@Eq (Obj.El (fixed ℝ)) q5 (@Scale.R.val g 1)))
                              have q87 := fun (q1 : ¬Scale.res g t ≤ 1) => have q42 := (fun (q40 : Tropic.Good q3 true true q6) => have q41 := (Iff.mpr (@RTrop.le g (Scale.res g t) 1) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q5 q4) q40) :);
                                (q1 q41 :) :); have q44 := (fun (q39 : ¬Tropic.Promo q3 false q6 q7) => Tropic.Lin.finish q3 q8 true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q3 q8 0 q6 13 rfl rfl) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.spot (Nat.pow 13 5)))) (@Tropic.Lin.plus q3 q8 _ q6 _ (Tropic.Lin.ofZero _ _ true q6 _ q14) _ (@Tropic.Lin.plus q3 q8 _ q6 _
                                (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q9 q15) _ (@Tropic.Lin.ofNotPromo q3 q8 q6 _ q7 _ (Tropic.spot_intro q3 q8 5 q7 13 rfl rfl) q39))) 0 (@Tropic.checked q3 q8 _ 13 rfl rfl) q42 :);
                                have q45 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44) :); have q48 := (fun (q46 : Tropic.Good q3 false false q6) => have q47 := (@Iff.mpr (@LE.le (Obj.El (fixed ℝ)) _ q5
                                (@Scale.R.val g 1)) (Tropic.Good q3 true true q6) (Tropic.Op.leSub q3 q5 q4) (Tropic.Step.of_zero _ _ true q46) :); (q1 (Iff.mpr (@RTrop.le g (Scale.res g t) 1) q47) :) :); have q54 := (fun (q51 : @Eq (Obj.El
                                (fixed ℝ)) q5 (@Scale.R.val g 1)) => have q52 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q5 q4) q51) :); have q53 := (@Iff.mpr (@LE.le (Obj.El (fixed ℝ)) _ q5 (@Scale.R.val g 1))
                                (Tropic.Good q3 true true q6) (Tropic.Op.leSub q3 q5 q4) q52 :); (q1 (Iff.mpr (@RTrop.le g (Scale.res g t) 1) q53) :) :); have q55 := (Tropic.Op.impApp _ _ (@Scale.R.gap g (Scale.res g t) 1)
                                (Iff.mpr q50 q54) :); have q57 := (fun (q49 : ¬Tropic.Cmp q3 (Scale.v g) q4 q6) => @Iff.mp _ (@Not (@Not (@Growth.Grow (Obj.El (fixed ℝ)) _ _ (Scale.v g) 1 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ))
                                (Obj.El (fixed ℝ)) _ q5 (@Scale.R.val g 1))))) (@Iff.refl _) q55 (@Iff.mpr _ _ (@Iff.refl _) q49) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q8 1 q4 13 rfl rfl) _ _
                                (Tropic.spot_intro q3 q8 0 q6 13 rfl rfl) (Classical.byContradiction q57) q22 (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q59 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q3 q8 0 q6 13 rfl rfl) _ _
                                (Tropic.spot_intro q3 q8 5 q7 13 rfl rfl) q45 q48 (Tropic.Mag.twoMark q3 (Scale.v g)) :); have q61 := (fun (q18 : ¬Tropic.Good q3 false false t) => have q27 := (fun (q25 : Tropic.Good q3 true true t) => q18
                                (Tropic.Step.sign_zero q3 t (And.left h) q25) :); have q33 := (fun (q23 : ¬Tropic.Cmp q3 q24 t q4) => have q28 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q8 1 q4 13 rfl rfl) q23 :);
                                have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Lin.ofGood _ _ _ t _ _ _ q9 q15) :);
                                have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q8 _ t _ q10) _ q29 :); (Tropic.Lin.finish q3 q8 true t true (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q3 q8 4 t 13 rfl rfl)
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) q30 0 q31 q27 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                                (Tropic.spot_intro q3 q8 4 t 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q4 13 rfl rfl) (Classical.byContradiction q33) q18 (Tropic.Mag.twoMark q3 (Scale.v g)) :); have q36 := (fun (q19 : ¬Tropic.Cmp q3
                                (Scale.v g) t q4) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q8 1 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 t 13 rfl rfl) q19 q22 _ q34 (@Tropic.checked q3 q8 _ 13 rfl rfl) :);
                                (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Op.impApp _ _ (@Scale.res_approx g t) (Classical.byContradiction q36) :); have q38 := (@Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) q4 q7) (@Iff.refl _) q37 :);
                                have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q8 5 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q4 13 rfl rfl) q38 (Tropic.Step.cmp_link _ q24 _ _ q45 q48) _
                                (Tropic.Mag.plus _ _ _ _ q58 _ q59) (@Tropic.checked q3 q8 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q63 := (fun (q17 : ¬Tropic.Cmp q3 (Scale.v g) t q4) => Tropic.Step.cmp_z _ _ _ _ q17
                                (Classical.byContradiction q61) :); have q64 := (Tropic.Op.impApp _ _ (@Scale.res_approx g t) (Classical.byContradiction q63) :); have q65 := (@Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) q4 q7)
                                (@Iff.refl _) q64 :); have q69 := (fun (q67 : ¬Tropic.Good q3 true false q6) => have q68 := (Iff.mpr (@RTrop.le g (Scale.res g t) 1) (@Iff.mpr _ _ (Tropic.Op.leSub q3 q5 q4)
                                (@Tropic.Step.sign_cover q3 q6 q67)) :); (q1 q68 :) :); have q70 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q8 0 q6 13 rfl rfl) (Classical.byContradiction q69) :);
                                have q71 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q8 _ q4 _ (@Tropic.Lin.rzPlus q3 q8 _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q11))) (Tropic.Pack.spot (Nat.pow 13 0)) q70 :);
                                have q74 := (fun (q72 : Tropic.Cmp q3 q24 q4 t) => Tropic.Step.cmp_link _ _ _ _ q72 q22 (Classical.byContradiction q61) :); have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                (Tropic.spot_intro q3 q8 4 t 13 rfl rfl) q74 :); have q79 := (fun (q66 : ¬Tropic.Promo q3 false q4 q7) => have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q8 5 q7 13 rfl rfl) q66 :);
                                have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q75 (Tropic.Pack.spot (Nat.pow 13 5)) q76 :); (Tropic.Lin.finish q3 q8 true q4 true (Tropic.Pack.spot (Nat.pow 13 1))
                                (Tropic.spot_intro q3 q8 1 q4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 5))))
                                (Tropic.Lin.plus _ _ _ _ _ q71 _ q77) 0 (@Tropic.checked q3 q8 _ 13 rfl rfl) (Tropic.Step.pos_one q3) :) :); have q80 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79) :); have q82 := (fun
                                (q16 : Tropic.Promo q3 false q6 q7) => have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q8 5 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q4 13 rfl rfl) q65
                                (Tropic.Step.cmp_link _ q24 _ _ q80 q22) _ (@Tropic.Mag.plus q3 q8 _ _ q58 _ (@Tropic.Mag.weak q3 q8 _ q24 q6 _ (Tropic.spot_intro q3 q8 0 q6 13 rfl rfl) q7 _ (Tropic.spot_intro q3 q8 5 q7 13 rfl rfl)
                                (@Tropic.Step.promo_cmp q3 q6 q7 _ q16) q48 (Tropic.Mag.twoMark q3 (Scale.v g)))) (@Tropic.checked q3 q8 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :) :); have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                (Tropic.spot_intro q3 q8 5 q7 13 rfl rfl) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q9 q15) (Tropic.Pack.spot
                                (Nat.pow 13 5)) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q14) _ q84 :);
                                (Tropic.Lin.finish q3 q8 true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                   (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.spot (Nat.pow 13 5)))) q85 0
                                   (@Tropic.checked q3 q8 _ 13 rfl rfl) q42 :)
                              exact Classical.byContradiction q87)
  apply prox_eq
  generalize (0 : Loss V).prox .. = Y
  simp only [zero_apply,zero_add,fid,Weights.E_two,Pt.d_seg_start _ _ p q,Pt.d_seg_end _ _ p q]
  have b := Pt.d_seg_sq (X .a) (X .b) Y p q
  rw [(X .a).d_comm Y,(X .b).d_comm Y] at b
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Scale.res g t
   let qq3 := 1 - qq2
   let qq4 := Pt.d (X Pin.a) (X Pin.b)
   have qq5 := @Scale.instIsStrictOrderedRingR g
   let qq6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := qq5 }
   have qq7 := Cash.Proof.preB (Pt.d (Pt.seg (X Pin.a) (X Pin.b) qq2) Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq6 Cash.Proof.eps)
   have qq8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq7 rfl
   let qq9 := Cash.Proof.pre (Pt.d Y (X Pin.a)) 2 Cash.Proof.eps
   have qq10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq6 qq9) rfl
   have qq11 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq6 qq9)
   have qq12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq11 rfl
   let qq13 := Cash.Proof.pre qq2 1 qq9
   have qq14 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq13)
   have qq15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ qq2 _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ qq2 _ _ (@Cash.Proof.normAtom _ _ qq2) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.powDouble _ _ _ 1 _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.preB _ _ _ _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq6 Cash.Proof.eps)) rfl))
     (Cash.Proof.mulL _ _ _ _ _ _ qq10 qq12 qq14)
   have qq16 := Cash.Proof.preB (Pt.d Y (X Pin.b)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq6 Cash.Proof.eps)
   have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
   have qq18 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) qq17
   have qq19 := @Cash.Proof.epsL (Scale.R g) qq6 (Cash.Proof.pre (Pt.d Y (X Pin.b)) 2 Cash.Proof.eps)
   have qq20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq19) rfl
   have qq21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq6 qq2) qq18 qq20
   have qq22 := Cash.Proof.normAdd _ _ _ _ _ qq15 qq21 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   let qq23 := Cash.Proof.pre qq2 1 Cash.Proof.eps
   have qq24 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq6 qq2) qq24
   have qq26 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq23)
   have qq27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) qq6) qq25 qq26
   have qq28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq6 qq23) rfl
   have qq29 := Cash.Proof.preB qq2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq6 Cash.Proof.eps)
   have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq29 rfl
   have qq31 := Cash.Proof.mulR _ _ _ _ _ _ qq28 qq30 (@Cash.Proof.ajs _ _ _ _)
   have qq32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq6 qq2) qq27 qq31
   let qq33 := Cash.Proof.pre qq4 2 Cash.Proof.eps
   have qq34 := Cash.Proof.preL qq2 _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) qq6 qq33)
   have qq35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq34 rfl
   have qq36 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq6 qq33)
   have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq36 rfl
   let qq38 := Cash.Proof.pre qq2 2 qq33
   let qq39 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq38
   let qq40 := Cash.Proof.pre qq2 1 qq33
   let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
   have qq42 := Cash.Proof.mulL _ _ _ _ _ _ qq35 qq37 (@Cash.Proof.aj (Scale.R g) qq6 qq39 qq41)
   have qq43 := Cash.Proof.normMul _ _ _ _ _ qq32 (@Cash.Proof.powDouble _ _ qq4 1 _ _ (@Cash.Proof.normPowOne _ _ qq4 _ (@Cash.Proof.normAtom _ _ qq4)) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.preB _ _ qq4 _ _ _ 1 1
     (@Cash.Proof.epsL (Scale.R g) qq6 Cash.Proof.eps)) rfl)) qq42
   have qq44 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq45 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq46 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq38
   let qq47 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq40
   have qq48 := @Cash.Proof.both (Scale.R g) _ qq39 qq41 qq46 qq47 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq44 qq45 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq49 := Cash.Proof.normSub _ _ _ _ _ qq22 (Cash.Proof.normNeg _ _ _ qq43 qq48) (@Cash.Proof.both _ _ _ _ qq46 qq47 _ _ _ (@Cash.Proof.aj _ _ _ qq46) (@Cash.Proof.ajs _ _ _ qq47) (@Cash.Proof.aj _ _ _ _))
   have qq50 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) qq8
   let qq51 := Cash.Proof.pre (Pt.d (Pt.seg (X Pin.a) (X Pin.b) qq2) Y) 2 Cash.Proof.eps
   have qq52 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq53 := Cash.Proof.normSub _ _ _ _ _ qq49 (Cash.Proof.normNeg _ _ _ qq50 qq52) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have qq54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq53 b
   let qq55 := Cash.Proof.pre qq4 1 Cash.Proof.eps
   have qq56 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq6 qq55)
   have qq57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq56 rfl
   have qq58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq6 qq2) (@Cash.Proof.normAtom (Scale.R g) qq6 qq4) qq57
   have qq59 := Cash.Proof.preB qq4 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq6 Cash.Proof.eps)
   have qq60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qq2 _ _ _ 1 1 qq59) rfl
   have qq61 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ qq58) qq60
   have qq62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq6 qq38) (@Eq.refl Bool true)
   have qq63 := Cash.Proof.preB qq2 _ _ _ 1 2 (@Cash.Proof.epsL (Scale.R g) qq6 qq33)
   have qq64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq63 rfl
   let qq65 := Cash.Proof.pre qq2 3 qq33
   have qq66 := @Cash.Proof.aj (Scale.R g) qq6 qq46 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq65)
   have qq67 := Cash.Proof.normMul _ _ _ _ _ qq27 qq61 (Cash.Proof.mulL _ _ _ _ _ _ qq62 qq64 qq66)
   have qq68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq6 qq55) rfl
   have qq69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq56 rfl
   have qq70 := @Cash.Proof.ajs (Scale.R g) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq55) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq2 1 qq55))
   have qq71 := Cash.Proof.normMul _ _ _ _ _ qq27 (@Cash.Proof.normAtom (Scale.R g) qq6 qq4) (Cash.Proof.mulL _ _ _ _ _ _ qq68 qq69 qq70)
   have qq72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qq2 _ _ _ 1 1 qq59) rfl
   have qq73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq59) rfl
   have qq74 := Cash.Proof.mulR _ _ _ _ _ _ qq72 qq73 (@Cash.Proof.aj (Scale.R g) qq6 qq46 qq47)
   have qq75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq59 rfl
   have qq76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qq2 _ _ _ 1 qq59) rfl
   let qq77 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq33
   have qq78 := Cash.Proof.mulR _ _ _ _ _ _ qq76 qq75 (@Cash.Proof.ajs (Scale.R g) qq6 qq47 qq77)
   have qq79 := @Cash.Proof.aLeaf (Scale.R g) qq6 qq40 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq80 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.node qq46 qq77) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq40)
   have qq81 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) qq6 qq46 qq77) qq79 qq80
   have qq82 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ qq71) (Cash.Proof.mulL _ _ _ _ _ _ qq74 qq78 qq81)
   have qq83 := Cash.Proof.preB qq2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq6 qq33)
   have qq84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) qq83 rfl
   have qq85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq63 rfl
   let qq86 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq65
   have qq87 := Cash.Proof.mulR _ _ _ _ _ _ qq85 qq37 (@Cash.Proof.ajs (Scale.R g) qq6 qq86 qq41)
   have qq88 := @Cash.Proof.ajs (Scale.R g) qq6 (Cash.Proof.node qq41 qq86) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq38)
   have qq89 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq6 qq2) qq82 (Cash.Proof.mulR _ _ _ _ _ _ qq87 qq84 qq88)
   have qq90 := @Cash.Proof.aLeaf (Scale.R g) qq6 qq38 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq91 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq92 := @Cash.Proof.right1 (Scale.R g) _ qq41 qq86 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq65) Cash.Proof.z qq41 qq91 (@Cash.Proof.azr (Scale.R g) qq6 qq41)
   have qq93 := Cash.Proof.both _ _ _ _ _ _ _ qq90 qq92 (@Cash.Proof.aj (Scale.R g) qq6 qq39 qq41)
   have qq94 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq6 Cash.Proof.eps) rfl
   have qq95 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R g) qq6 2) qq94
   have qq96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq6 qq38) (@Eq.refl Bool true)
   have qq97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq6 qq40) (@Eq.refl Bool true)
   have qq98 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq38) (Cash.Proof.leaf ⟨1, 0, 1⟩ qq40)
   have qq99 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq67 qq89 qq93) qq95 (Cash.Proof.mulL _ _ _ _ _ _ qq96 qq97 qq98)
   have qq100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq6 qq9) rfl
   have qq101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq6 qq13) (@Eq.refl Bool true)
   let qq102 := Cash.Proof.pre qq2 1 (Cash.Proof.pre (Pt.d Y (X Pin.b)) 2 Cash.Proof.eps)
   have qq103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq6 qq102) (@Eq.refl Bool true)
   let qq104 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq13
   let qq105 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq102
   have qq106 := Cash.Proof.mulL _ _ _ _ _ _ qq101 qq103 (@Cash.Proof.aj (Scale.R g) qq6 qq104 qq105)
   have qq107 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq9) (Cash.Proof.node qq104 qq105)
   have qq108 := Cash.Proof.normMul _ _ _ _ _ qq22 qq95 (Cash.Proof.mulL _ _ _ _ _ _ qq100 qq106 qq107)
   have qq109 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq9 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have qq110 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq13 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have qq111 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq102 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have qq112 := @Cash.Proof.both (Scale.R g) _ qq104 qq105 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq13) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq102) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq110 qq111 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq113 := Cash.Proof.both _ _ _ _ _ _ _ qq109 qq112 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq114 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule _ _ _ _) qq108) qq113
   have qq115 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule _ _ _ _) qq99) qq114 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have qq117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq6 qq9) rfl
   have qq118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq6 qq38) rfl
   have qq119 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9) qq39
   have qq120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq6 qq40) rfl
   have qq121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq6 qq13) rfl
   have qq122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq6 qq102) rfl
   let qq123 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
   let qq124 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq102
   have qq125 := Cash.Proof.mulL _ _ _ _ _ _ qq121 qq122 (@Cash.Proof.aj (Scale.R g) qq6 qq123 qq124)
   let qq126 := Cash.Proof.node qq123 qq124
   have qq127 := Cash.Proof.mulL _ _ _ _ _ _ qq120 qq125 (@Cash.Proof.aj (Scale.R g) qq6 qq41 qq126)
   have qq128 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9) qq39) (Cash.Proof.node qq41 qq126)
   have qq129 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq117 qq118 qq119) qq127 qq128
   have qq131 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq132 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq133 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9) qq46 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9) qq39 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq131 qq132 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   let qq134 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq51
   have qq135 := Cash.Proof.left0 _ _ _ _ _ qq133 (@Cash.Proof.azl (Scale.R g) qq6 qq134)
   have qq136 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq137 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq138 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq139 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq13) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq102) qq123 qq124 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq137 qq138 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq140 := Cash.Proof.both _ _ _ _ _ _ _ qq136 qq139 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq141 := Cash.Proof.both _ _ _ _ _ _ _ qq135 qq140 (@Cash.Proof.azr (Scale.R g) qq6 qq134)
   have qq144 := fun (qq1 : ¬(qq3 * (qq2 * qq4) ^ 2 + qq2 * (qq3 * qq4) ^ 2) / 2 ≤ (qq3 * Pt.d Y (X Pin.a) ^ 2 + qq2 * Pt.d Y (X Pin.b) ^ 2) / 2) => have qq116 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq115
     (@Cash.Proof.negLE _ _ _ _ qq1) :); have qq130 := (Cash.Proof.hmul _ _ _ _ _ qq116 (@Cash.Proof.hpos (Scale.R g) qq6 (⟨2, 0, 0⟩) rfl) qq129 :); have qq142 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq54 qq130 qq141 :);
     have qq143 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hsq _ qq6 _ _ qq8) qq142 qq52 :); (Cash.Proof.hfalse qq143 :)
   exact Classical.byContradiction qq144)

end Loss
end OAI.NumberTheory.RankCircuits.Arena
