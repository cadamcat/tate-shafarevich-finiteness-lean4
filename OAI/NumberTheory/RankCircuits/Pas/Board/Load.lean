-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Pas.Numbers
public import OAI.NumberTheory.RankCircuits.Pas.Board.Matrix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
open Igneous (pencilWidth shearBase)

variable {S A : Obj.{0}} {m : ℕˢ}

/-- Size condition for an integer spectator matrix. -/
def LoadsMat (P : zMat S) : Prop :=
  zHt P ≼ₐ[pasFuel] pencilWidth

def LoadsOn (r : ℝˢ) (z : S ⟶ᵢ fixed ℤ) : Prop :=
  ∀ s, (z s : ℝˢ) ≼ₐ[pasFuel] r

/-- Size condition for entering a dial. -/
abbrev LoadsRaw (k : S ⟶ᵢ fixed ℤ) := LoadsOn shearBase k

/-- Size condition for synthesis in steps of `drive`. -/
abbrev Loads (z : S ⟶ᵢ fixed ℤ) := LoadsOn pencilWidth z

namespace LoadsOn

variable {r : ℝˢ} {z w : S ⟶ᵢ fixed ℤ} {a : ℤˢ}

lemma zero : LoadsOn r (0 : S ⟶ᵢ fixed ℤ) := by intro s; simp; (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                have q5 := fun (q1 : ¬Grow pasFuel 0 r) => Tropic.Step.cmp_z q3 (ScaleSeq.Q 25000000) (Tropic.Step.zero q3) r q1 rfl
                                                                exact Classical.byContradiction q5)

lemma add (hz : LoadsOn r z) (hw : LoadsOn r w) : LoadsOn r (z+w) := by
  intro s; rw [Arr.add_apply]; push_cast; (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Hy ℝ) := hintCast (ieval z s) + hintCast (ieval w s)
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           let q6 := Tropic.Step.two q5
                                           have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => r) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (ieval w s)) fun h => hintCast
                                             (ieval z s)) }) 3 (hintCast (ieval z s)) 7 rfl rfl
                                           have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => r) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (ieval w s)) fun h => hintCast
                                             (ieval z s)) }) 2 (hintCast (ieval w s)) 7 rfl rfl
                                           have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => r) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (ieval w s)) fun h => hintCast
                                             (ieval z s)) }) 1 q2 7 rfl rfl
                                           have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (@Eq.refl (Obj.El (fixed ℝ)) q2)
                                           have q11 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                           have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => r) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (ieval w s)) fun h => hintCast
                                             (ieval z s)) }) 0 r 7 rfl rfl
                                           have q24 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => r) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (ieval w s)) fun h => hintCast (ieval z s)) })
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                           have q26 := fun (q1 : ¬Grow pasFuel q2 r) => have q13 := (Tropic.Step.cmp_z q5 (ScaleSeq.Q 25000000) q2 r q1 :); have q16 := (fun (q12 : Tropic.Cmp q5 q6 q2 (hintCast (ieval z s))) =>
                                             have q14 := (Tropic.Step.cmp_link q5 (ScaleSeq.Q 25000000) (hintCast (ieval z s)) r (hz s) (Tropic.Step.cmp_link _ _ _ _ q12 q13) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (@Tropic.spot_intro q5 _ 0 r 7 rfl rfl) _ _ q9 q1 q14 _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q7 r _ (@Tropic.spot_intro q5 _ 0 r 7 rfl rfl) (hz s)
                                             (Tropic.Step.cmp_link _ _ _ _ q12 q13) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q6 q2 _ q9 _ _ q7 q12 q13 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 _ _ 7 rfl rfl) :);
                                             (Tropic.Mag.finish _ _ q15 :) :); have q19 := (fun (q3 : ¬Tropic.Cmp q5 q6 q2 (hintCast (ieval w s))) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                                             (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q16) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q3) :); (Tropic.Lin.finish _ _ _ _ false _
                                             (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q17) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q13 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction q19) q13 :); have q21 := (Tropic.Step.cmp_link q5 (ScaleSeq.Q 25000000) (hintCast (ieval w s)) r (hw s) q20 :); have q23 := (Tropic.Mag.plus _ _ _ _
                                             (@Tropic.Mag.weak q5 _ _ _ _ _ q8 r _ q22 (hw s) q20 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q6 q2 _ q9 _ _ q8 (Classical.byContradiction q19) q13 (@Tropic.Mag.twoMark q5 _)) :);
                                             have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q9 q1 q21 _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
                                           exact Classical.byContradiction q26)

lemma neg (hz : LoadsOn r z) : LoadsOn r (-z) := by
  intro s; rw [Arr.neg_apply]; push_cast; (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Hy ℝ) := -hintCast (ieval z s)
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           have q6 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => r) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (ieval z s)) fun h =>
                                             Tropic.Step.zero q5) }) 1 q2 7 rfl rfl
                                           have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => r) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (ieval z s)) fun h =>
                                             Tropic.Step.zero q5) }) 2 (hintCast (ieval z s)) 7 rfl rfl
                                           have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => r) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (ieval z s)) fun h =>
                                             Tropic.Step.zero q5) }) 3 (Tropic.Step.zero q5) 7 rfl rfl
                                           have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.negRow q5 (hintCast (ieval z s)))
                                           have q10 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q9)
                                           have q17 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => r) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (ieval z s)) fun h =>
                                             Tropic.Step.zero q5) }) 0 r 7 rfl rfl
                                           have q19 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => r) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (ieval z s)) fun h => Tropic.Step.zero q5) })
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                           have q21 := fun (q1 : ¬Grow pasFuel q2 r) => have q12 := (Tropic.Step.cmp_z q5 (ScaleSeq.Q 25000000) q2 r q1 :); have q14 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hintCast
                                             (ieval z s))) => have q11 := (Tropic.Lin.plus q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => r) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast (ieval z s)) fun h =>
                                             Tropic.Step.zero q5) }) false q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ false q2 true _ _ q8 rfl) (Tropic.Pack.spot (Nat.pow 7 2))
                                             (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q3) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q10 _ q11) 0
                                             (@Tropic.checked q5 _ _ 7 rfl rfl) q12 :) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q12 :); have q16 := (Tropic.Step.cmp_link q5 (ScaleSeq.Q 25000000)
                                             (hintCast (ieval z s)) r (hz s) q15 :); have q18 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q7 r _ q17 (hz s) q15 (@Tropic.Mag.rootMark q5 _)) _
                                             (@Tropic.Mag.weak q5 _ _ _ q2 _ q6 _ _ q7 (Classical.byContradiction q14) q12 (@Tropic.Mag.twoMark q5 _)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q6 q1 q16 _ q18 q19 :);
                                             (Tropic.Mag.finish _ _ q20 :)
                                           exact Classical.byContradiction q21)

lemma sub (hz : LoadsOn r z) (hw : LoadsOn r w) : LoadsOn r (z-w) :=
  sub_eq_add_neg z w ▸ hz.add hw.neg

lemma smul (hz : LoadsOn r z) (ha : (a : ℝˢ) ≼ₐ[pasFuel] 1) : LoadsOn r (a • z) := by
  intro s; rw [Arr.smul_apply]; push_cast; (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Hy ℝ) := hintCast (ieval z s)
                                            let q3 := hintCast a * q2
                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                            let q8 := ScaleSeq.Q 25000000
                                            have q10 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => r) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) (Tropic.fork q6 3 (fun h =>
                                              hintCast a) fun h => q2)) }) 2 (Tropic.Step.one q6) 11 rfl rfl
                                            have q11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q10)
                                            have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => r) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) (Tropic.fork q6 3 (fun h =>
                                              hintCast a) fun h => q2)) }) 3 (hintCast a) 11 rfl rfl
                                            have q13 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => r) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) (Tropic.fork q6 3 (fun h =>
                                              hintCast a) fun h => q2)) }) 4 q2 11 rfl rfl
                                            have q14 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => r) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) (Tropic.fork q6 3 (fun h =>
                                              hintCast a) fun h => q2)) }) 1 q3 11 rfl rfl
                                            have q16 := Tropic.Mag.ofUnit q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => r) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) (Tropic.fork q6 3 (fun h =>
                                              hintCast a) fun h => q2)) }) q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q11
                                            have q24 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => r) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) (Tropic.fork q6 3 (fun h =>
                                              hintCast a) fun h => q2)) }) 0 r 11 rfl rfl
                                            have q25 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => r) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) (Tropic.fork q6 3 (fun h =>
                                              hintCast a) fun h => q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                            have q27 := fun (q1 : ¬Grow pasFuel q3 r) => have q9 := (fun (q4 : Tropic.Good q6 false false q2) => have q7 := (Tropic.Step.prod_right q6 (hintCast a) q2 q3 rfl q4 :);
                                              (Tropic.Step.cmp_z q6 q8 q3 r q1 q7 :) :); have q15 := (Tropic.Mag.ofMul _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (Obj.El (fixed ℝ)) q3) (Tropic.Step.cmp_z q6 q8 q3 r q1) :);
                                              have q17 := (Tropic.Mag.ofUnit q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => r) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) (Tropic.fork q6 3 (fun h =>
                                              hintCast a) fun h => q2)) }) q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 11 1)))) q15 :); have q20 := (fun (q18 : Tropic.Good q6 false false (hintCast a)) => have q19 := (Tropic.Step.prod_left q6 (hintCast a) q2 q3 rfl q18 :);
                                              (Tropic.Step.cmp_z q6 q8 q3 r q1 q19 :) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q10 ha q20 (Tropic.Mag.rootMark q6 q8) :); have q22 := (Tropic.Mag.plus _ _ _ _
                                              (@Tropic.Mag.weak q6 _ q8 q8 q2 _ q13 r _ (@Tropic.spot_intro q6 _ 0 r 11 rfl rfl) (hz s) q9 (@Tropic.Mag.rootMark q6 q8)) _ q21 :); have q23 := (Tropic.Mag.plus _ _ _ _
                                              (Tropic.Mag.plus _ _ _ _ q16 _ q17) _ q22 :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q14 q1 (Tropic.Step.cmp_link q6 q8 q2 r (hz s) q9) _ q23 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                            exact Classical.byContradiction q27)

lemma const (ha : (a : ℝˢ) ≼ₐ[pasFuel] r) : LoadsOn r (iconst S a) := by
  intro s; rw [iconst_apply]; exact ha

lemma comp (hz : LoadsOn r z) (f : A ⟶ᵢ S) : LoadsOn r (icomp z f) := by
  intro s; rw [icomp_apply]; exact hz _

lemma raw (hz : Loads z) : LoadsRaw z := by intro s; (set_option backward.isDefEq.respectTransparency false in
                                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                      have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                      let q7 := Igneous.expU 5119
                                                      have q8 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => ScaleSeq.Q 1000000000000) fun h =>
                                                                                           Tropic.Step.cost q4 (ScaleSeq.Q 1000000000000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7) fun h => hintCast (ieval z s)) (Tropic.fork q4 5
                                                        (fun h => ScaleSeq.Q 1000000000) fun h => Tropic.Step.cost q4 (ScaleSeq.Q 1000000000))) }) 2 (Tropic.Step.cost q4 (ScaleSeq.Q 1000000000000)) 11 rfl rfl
                                                      let q9 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (ScaleSeq.Q 1000000000) (ScaleSeq.Q 1000000000000)) (ScaleSeq.Q 25000000)
                                                      have q10 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q9)
                                                      have q11 := Tropic.Mag.marked _ _ _ _ _ q8 (Tropic.Mag.rightMark _ _ _ _ q10)
                                                      have q12 := Tropic.Step.cost_lb q4 (ScaleSeq.Q 1000000000000)
                                                      have q13 := @Nat.le_of_ble_eq_true (Nat.succ 1000000000) 1000000000000 rfl
                                                      have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (ScaleSeq.Q 1000000000) (ScaleSeq.Q 1000000000000) (Tropic.Step.one q4)) (@Iff.refl _) (ScaleSeq.Q_gap q13)
                                                      let q15 := Tropic.Step.two q4
                                                      have q16 := Tropic.Mag.weak _ _ _ q15 _ _ (@Tropic.spot_intro q4 _ 1 _ 11 rfl rfl) _ _ q8 q12 (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q4 q9)
                                                      have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q11 _ q16)
                                                      have q18 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => ScaleSeq.Q 1000000000000) fun h =>
                                                                                            Tropic.Step.cost q4 (ScaleSeq.Q 1000000000000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7) fun h => hintCast (ieval z s)) (Tropic.fork q4 5
                                                        (fun h => ScaleSeq.Q 1000000000) fun h => Tropic.Step.cost q4 (ScaleSeq.Q 1000000000))) }) 0 (Tropic.Step.one q4) 11 rfl rfl
                                                      have q19 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => ScaleSeq.Q 1000000000000) fun h =>
                                                                                            Tropic.Step.cost q4 (ScaleSeq.Q 1000000000000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7) fun h => hintCast (ieval z s)) (Tropic.fork q4 5
                                                        (fun h => ScaleSeq.Q 1000000000) fun h => Tropic.Step.cost q4 (ScaleSeq.Q 1000000000))) }) 1 (ScaleSeq.Q 1000000000000) 11 rfl rfl
                                                      have q20 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => ScaleSeq.Q 1000000000000) fun h =>
                                                                                         Tropic.Step.cost q4 (ScaleSeq.Q 1000000000000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7) fun h => hintCast (ieval z s)) (Tropic.fork q4 5
                                                        (fun h => ScaleSeq.Q 1000000000) fun h => Tropic.Step.cost q4 (ScaleSeq.Q 1000000000))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                      have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q19 q14 q6 _ q17 q20
                                                      have q24 := fun (q22 : Tropic.Good q4 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q7) (@And.left _ _
                                                        (@Igneous.expU_large _)) (Tropic.Step.of_zero q4 q7 true q22)
                                                      have q25 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => ScaleSeq.Q 1000000000000) fun h =>
                                                                                            Tropic.Step.cost q4 (ScaleSeq.Q 1000000000000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7) fun h => hintCast (ieval z s)) (Tropic.fork q4 5
                                                        (fun h => ScaleSeq.Q 1000000000) fun h => Tropic.Step.cost q4 (ScaleSeq.Q 1000000000))) }) 3 q7 11 rfl rfl
                                                      have q26 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => ScaleSeq.Q 1000000000000) fun h =>
                                                                                            Tropic.Step.cost q4 (ScaleSeq.Q 1000000000000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7) fun h => hintCast (ieval z s)) (Tropic.fork q4 5
                                                        (fun h => ScaleSeq.Q 1000000000) fun h => Tropic.Step.cost q4 (ScaleSeq.Q 1000000000))) }) 4 (hintCast (ieval z s)) 11 rfl rfl
                                                      have q31 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
                                                      have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (ScaleSeq.Q 25000000) (ScaleSeq.Q 1000000000) (Tropic.Step.one q4)) (@Iff.refl _) (ScaleSeq.Q_gap q31)
                                                      have q33 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => ScaleSeq.Q 1000000000000) fun h =>
                                                                                            Tropic.Step.cost q4 (ScaleSeq.Q 1000000000000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7) fun h => hintCast (ieval z s)) (Tropic.fork q4 5
                                                        (fun h => ScaleSeq.Q 1000000000) fun h => Tropic.Step.cost q4 (ScaleSeq.Q 1000000000))) }) 5 (ScaleSeq.Q 1000000000) 11 rfl rfl
                                                      have q34 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => ScaleSeq.Q 1000000000000) fun h =>
                                                                                            Tropic.Step.cost q4 (ScaleSeq.Q 1000000000000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7) fun h => hintCast (ieval z s)) (Tropic.fork q4 5
                                                        (fun h => ScaleSeq.Q 1000000000) fun h => Tropic.Step.cost q4 (ScaleSeq.Q 1000000000))) }) 6 (Tropic.Step.cost q4 (ScaleSeq.Q 1000000000)) 11 rfl rfl
                                                      have q35 := Tropic.Mag.weak _ _ _ q15 _ _ q33 _ _ q34 (Tropic.Step.cost_lb q4 (ScaleSeq.Q 1000000000)) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q4 q9)
                                                      have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q9 _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) (@Tropic.Mag.leftMark q4 q9 _ _ q10)) _ q35
                                                      have q39 := Tropic.Mag.strong _ _ q9 _ _ _ q18 _ _ q25 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Igneous.expU_large _))) q6
                                                      have q43 := fun (q1 : ¬Grow pasFuel (hintCast (ieval z s)) shearBase) => have q27 := (Tropic.Mag.strong _ _ q9 _ _ _ q25 _ _ q26 q1 q24 :); have q28 := (Tropic.Mag.plus _ _ _ _
                                                        (@Tropic.Mag.ofUnit q4 _ q9 _ (@Tropic.Mag.ofOne q4 _ _ q18)) _ q27 :); have q29 := (Tropic.Step.cmp_z q4 (ScaleSeq.Q 25000000) (hintCast (ieval z s)) q7 q1 :);
                                                        have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) (hz s) q29 (@Tropic.Mag.rightMark q4 q9 _ _ (Tropic.Mag.rootMark q4 q9)) :);
                                                        have q37 := (Tropic.Mag.plus _ _ _ _ q28 _ (Tropic.Mag.plus _ _ _ _ q30 _ q36) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q4 _ 3 q7 11 rfl rfl)
                                                        (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Igneous.expU_large _))) q6 _ q37 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ q9 _
                                                        (@Tropic.Mag.ofUnit q4 _ q9 _ (@Tropic.Mag.ofOne q4 _ _ q18)) _ q30) _ (Tropic.Mag.plus _ _ _ _ q39 _ q36) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q26 q1 q24 _ q40
                                                        (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q42 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q38) q41 :); (Tropic.Mag.finish _ _ q42 :)
                                                      exact Classical.byContradiction q43)

lemma driven (hz : Loads z) : LoadsRaw (drive • z) := by
  intro s; rw [Arr.smul_apply]; push_cast; (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Hy ℝ) := hintCast drive
                                            let q3 := q2 * hintCast (ieval z s)
                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                            let q7 := Tropic.Step.one q6
                                            have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                            let q11 := Igneous.expU 5119
                                            let q12 := Tropic.Step.zero q6
                                            have q14 := fun (q10 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q12 q11) (@And.left _ _ (@Igneous.expU_large _))
                                              (Tropic.Step.of_zero q6 q11 true q10)
                                            let q15 := ScaleSeq.Q 25000000
                                            let q16 := ScaleSeq.Q 1000000000
                                            let q17 := ScaleSeq.Q 10000000
                                            let q18 := q17 ^ 22
                                            let q19 := pencilWidth * q18
                                            let q20 := shearBase / q19
                                            let q21 := Tropic.Op.sub q6 q2 q20
                                            let q22 : (Tropic.Basis q6) := { base := 107, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11) (Tropic.fork q6 2 (fun h => q2) fun h =>
                                                                               hintCast (ieval z s))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => q16) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q16) fun h => q21)))
                                                                               (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => ScaleSeq.Q 1000000000000) fun h => Tropic.Step.cost q6 (ScaleSeq.Q 1000000000000))
                                              (Tropic.fork q6 10 (fun h => q20) fun h => q17)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q18) fun h => q19) (Tropic.fork q6 14 (fun h => Tropic.Op.inv q6 q19) (Tropic.fork q6 15
                                              (fun h => q20 - 1) fun h => Tropic.Op.sub q6 (q20 - 1) q2)))) }
                                            have q24 := Tropic.spot_intro q6 q22 3 (hintCast (ieval z s)) 107 rfl rfl
                                            have q28 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (ScaleSeq.Q 1000000000000) q15) q16)
                                            have q29 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
                                            have q32 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
                                            have q33 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q16 q7) (@Iff.refl _) (ScaleSeq.Q_gap q32)
                                            let q34 := Tropic.Step.two q6
                                            have q35 := Tropic.spot_intro q6 q22 6 (Tropic.Step.cost q6 q16) 107 rfl rfl
                                            have q36 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (ScaleSeq.Q 1000000000000) q15) q16)
                                            have q37 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q22 5 q16 107 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q33) q36
                                            have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q22 _ q16 _ (@Tropic.spot_intro q6 q22 6 _ 107 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q16 q28)) _ q37
                                            have q40 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q21 _ (Tropic.spot_intro q6 q22 7 q21 107 rfl rfl) q20 _
                                              (@Tropic.spot_intro q6 q22 10 q20 107 rfl rfl) q2 _ (Tropic.spot_intro q6 q22 2 q2 107 rfl rfl) (@Tropic.Op.subRow q6 q2 q20)))
                                            have q42 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q22 0 q7 107 rfl rfl)
                                            have q43 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q42) 22
                                            have q48 := fun (q46 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q12 q17) (@And.left _ _ (@ScaleSeq.Q_large _))
                                              (Tropic.Step.of_zero q6 q17 true q46)
                                            have q49 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q22 11 q17 107 rfl rfl) _ _ (Tropic.spot_intro q6 q22 12 q18 107 rfl rfl) _ rfl q48
                                            have q50 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q49)
                                            have q55 := fun (q52 : Tropic.Good q6 false false q18) => have q53 := (Tropic.Step.of_zero q6 q17 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q17 q18 21 rfl) q52) :);
                                              (@Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q12 q17) (@And.left _ _ (@ScaleSeq.Q_large _)) q53 :)
                                            have q56 := Tropic.Step.prod_nz q6 q16 q18 q19 rfl (Tropic.Step.cmp_z _ _ _ _ q33) q55
                                            have q57 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q22 5 q16 107 rfl rfl) _ _ (Tropic.spot_intro q6 q22 12 q18 107 rfl rfl) _ _ (Tropic.spot_intro q6 q22 13 q19 107 rfl rfl) rfl q56
                                            have q58 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q57)
                                            have q59 := Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofInv q6 q22 q19 _ (Tropic.spot_intro q6 q22 13 q19 107 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 14 _ 107 rfl rfl) rfl q56)
                                            have q60 := Tropic.Mag.ofUnit _ _ q15 _ q59
                                            have q63 := fun (q61 : Tropic.Good q6 false false (Tropic.Op.inv q6 q19)) => Tropic.Step.prod_nz q6 q16 q18 q19 rfl (Tropic.Step.cmp_z _ _ _ _ q33) q55 (@Iff.mp _ _
                                              (@Tropic.Step.inv_good q6 q19 _ rfl _ _) q61)
                                            have q64 := Tropic.Step.prod_nz q6 q11 (Tropic.Op.inv q6 q19) q20 (Tropic.Op.divRow q6 q11 q19) q14 q63
                                            have q65 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q22 1 q11 107 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 14 _ 107 rfl rfl) _ _ (Tropic.spot_intro q6 q22 10 q20 107 rfl rfl)
                                              (Tropic.Op.divRow q6 q11 q19) q64
                                            have q66 := Tropic.Mag.strong _ _ q15 _ _ _ (Tropic.spot_intro q6 q22 0 q7 107 rfl rfl) _ _ (Tropic.spot_intro q6 q22 11 q17 107 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (@ScaleSeq.Q_large _))) q9
                                            have q72 := Tropic.Mag.ofUnit _ _ q15 _ q65
                                            have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 15 _ 107 rfl rfl) q7 _ (Tropic.spot_intro q6 q22 0 q7 107 rfl rfl) q20 _
                                              (Tropic.spot_intro q6 q22 10 q20 107 rfl rfl) (@Tropic.Op.subRow q6 q20 q7)) _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 16 _ 107 rfl rfl) q2 _
                                              (Tropic.spot_intro q6 q22 2 q2 107 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 15 _ 107 rfl rfl) (@Tropic.Op.subRow q6 _ q2)) _ (@Tropic.Lin.radd q6 q22 q21 _
                                              (Tropic.spot_intro q6 q22 7 q21 107 rfl rfl) q20 _ (Tropic.spot_intro q6 q22 10 q20 107 rfl rfl) q2 _ (Tropic.spot_intro q6 q22 2 q2 107 rfl rfl) (@Tropic.Op.subRow q6 q2 q20)))
                                            have q85 := Tropic.spot_intro q6 q22 16 (Tropic.Op.sub q6 (q20 - 1) q2) 107 rfl rfl
                                            have q86 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (q20 - 1) q2)) (@Tropic.Op.leSub q6 _ q2) (@And.left _ _ drive_round)
                                            have q98 := @Iff.mp _ (¬Tropic.Cmp q6 (ScaleSeq.Q 1000000000000) q11 q7) (@Iff.refl _) (@And.right _ _ (@Igneous.expU_large _))
                                            have q99 := Tropic.checked q6 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 2)) (Tropic.Pack.spot (Nat.pow 107 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 4)))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 5)) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 107 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 6))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 2))))
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 7)))))))) 107 rfl rfl
                                            have q102 := Tropic.spot_intro q6 q22 8 (ScaleSeq.Q 1000000000000) 107 rfl rfl
                                            have q103 := Tropic.Step.cost_lb q6 (ScaleSeq.Q 1000000000000)
                                            have q104 := @Nat.le_of_ble_eq_true (Nat.succ 1000000000) 1000000000000 rfl
                                            have q105 := @Iff.mp _ (¬Tropic.Cmp q6 q16 (ScaleSeq.Q 1000000000000) q7) (@Iff.refl _) (ScaleSeq.Q_gap q104)
                                            have q106 := Tropic.Mag.weak _ _ _ q34 _ _ q102 _ _ (@Tropic.spot_intro q6 q22 9 _ 107 rfl rfl) q103 (Tropic.Step.cmp_z _ _ _ _ q105) q36
                                            have q107 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q22 _ _ _ (@Tropic.spot_intro q6 q22 9 _ 107 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q15 (Tropic.Mag.leftMark _ _ _ _ q28))) _ q106
                                            have q108 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q22 _ _ q42) _ q107
                                            have q109 := Tropic.checked q6 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 107 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 107 8))))))) 107 rfl rfl
                                            have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q7 107 rfl rfl) _ _ q102 q105 q9 _ q108 q109
                                            have q112 := fun (q1 : ¬Grow pasFuel q3 shearBase) => have q23 := (Tropic.Mag.strong _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (ScaleSeq.Q 1000000000000) q15) q16) _ _ _
                                              (Tropic.spot_intro q6 q22 1 q11 107 rfl rfl) _ _ (Tropic.spot_intro q6 q22 4 q3 107 rfl rfl) q1 q14 :); have q27 := (fun (q25 : Tropic.Good q6 false false (hintCast (ieval z s))) =>
                                              have q26 := (Tropic.Step.prod_right q6 q2 (hintCast (ieval z s)) q3 rfl q25 :); (Tropic.Step.cmp_z q6 q15 q3 q11 q1 q26 :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _
                                              (Tropic.spot_intro q6 q22 5 q16 107 rfl rfl) (hz s) q27 q29 :); have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofMul q6 _ q2 _
                                              (@Tropic.spot_intro q6 _ 2 q2 107 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 107 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 4 q3 107 rfl rfl) rfl (@Tropic.Step.cmp_z q6 _ q3 _ q1))) _
                                              (Tropic.Mag.plus _ _ _ _ q23 _ q30) :); have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.ofUnit q6 q22 q15 _ (@Tropic.Mag.ofMul q6 q22 q2 _
                                              (Tropic.spot_intro q6 q22 2 q2 107 rfl rfl) _ _ q24 q3 _ (Tropic.spot_intro q6 q22 4 q3 107 rfl rfl) rfl (@Tropic.Step.cmp_z q6 q15 q3 q11 q1))) :);
                                              have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q6 q22 5 q16 107 rfl rfl) (hz s) q27 (Tropic.Mag.rootMark q6 q15) :); have q51 := (Tropic.Mag.plus _ _ _ _ q44 _
                                              (Tropic.Mag.plus _ _ _ _ q45 _ q50) :); have q69 := (fun (q67 : Tropic.Good q6 false false q2) => have q68 := (Tropic.Step.prod_left q6 q2 (hintCast (ieval z s)) q3 rfl q67 :);
                                              (Tropic.Step.cmp_z q6 q15 q3 q11 q1 q68 :) :); have q75 := (fun (q41 : Tropic.Cmp q6 q34 q2 q20) => have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 2 q2 107 rfl rfl) _ _
                                              (Tropic.spot_intro q6 q22 10 q20 107 rfl rfl) q41 q69 (Tropic.Mag.twoMark q6 q15) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q66 22) _ q70 :);
                                              have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q58 _ q60) _ (Tropic.Mag.plus _ _ _ _ q72 _ q71) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                              (Tropic.spot_intro q6 q22 1 q11 107 rfl rfl) _ _ (Tropic.spot_intro q6 q22 4 q3 107 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q51 _ q73) (@Tropic.checked q6 q22 _ 107 rfl rfl) :);
                                              (Tropic.Mag.finish _ _ q74 :) :); have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 10 q20 107 rfl rfl) q75 :); have q80 := (fun
                                              (q39 : ¬Tropic.Cmp q6 q34 q2 q21) => have q77 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 7 q21 107 rfl rfl) q39 :); have q78 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.spot (Nat.pow 107 10)) q76 (Tropic.Pack.spot (Nat.pow 107 7)) q77 :); (Tropic.Lin.finish q6 q22 false q2 false (Tropic.Pack.spot (Nat.pow 107 2))
                                              (Tropic.spot_intro q6 q22 2 q2 107 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 7)) (Tropic.Pack.spot (Nat.pow 107 10)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 10)) (Tropic.Pack.spot (Nat.pow 107 7)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q78) 0
                                              (@Tropic.checked q6 q22 _ 107 rfl rfl) q69 :) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 2 q2 107 rfl rfl) _ _ (Tropic.spot_intro q6 q22 7 q21 107 rfl rfl)
                                              (Classical.byContradiction q80) q69 q36 :); have q92 := (fun (q89 : Tropic.Good q6 true false q21) => have q90 := (Tropic.Step.sign_zero _ _ q89 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q2 q20)
                                              (@And.right _ _ drive_round)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q69 q90 :) :); have q94 := (fun (q82 : ¬Tropic.Cmp q6 q34 q21 q7) =>
                                              have q84 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q22 0 q7 107 rfl rfl) q82 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 107 0))) q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 16))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q85 q86) :); have q88 := (Tropic.Lin.plus _ _ _ _ _
                                              (Tropic.Lin.ofZero _ _ true q21 _ q83) _ q87 :); (Tropic.Lin.finish q6 q22 true q21 false (Tropic.Pack.spot (Nat.pow 107 7)) (Tropic.spot_intro q6 q22 7 q21 107 rfl rfl) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 15)) (Tropic.Pack.spot (Nat.pow 107 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 10))))
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 16)) (Tropic.Pack.spot (Nat.pow 107 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 15))))
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 7)) (Tropic.Pack.spot (Nat.pow 107 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 2)))))) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 16))))) q88 0 (@Tropic.checked q6 q22 _ 107 rfl rfl) q92 :) :);
                                              have q95 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q69 :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 7 q21 107 rfl rfl) _ _
                                              (Tropic.spot_intro q6 q22 0 q7 107 rfl rfl) (Classical.byContradiction q94) q95 q36 :); have q97 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q81 _ q96) :);
                                              have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q7 107 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q11 107 rfl rfl) q98 q9 _ (Tropic.Mag.plus _ _ _ _ q31 _ q97) q99 :);
                                              have q101 := (Tropic.Mag.joinOut _ _ _ _ q100 (@Tropic.Mag.forceOut q6 q22 _ q15 q7 _ (Tropic.spot_intro q6 q22 0 q7 107 rfl rfl) q16 _ (Tropic.spot_intro q6 q22 5 q16 107 rfl rfl) q33 q9 _
                                              (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.ofUnit q6 q22 _ _ q42) _ q38) (@Tropic.checked q6 q22 _ 107 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q110) :)
                                            exact Classical.byContradiction q112)

end LoadsOn

lemma hpNode_bdd (x : HP S (HFin m)) (s : S) :
    0 ≤ (hpNode x s : ℝˢ) ∧ (hpNode x s : ℝˢ) < m := by
  (suffices q0 : ∀ {x5 : Type}, ∀ {x6 : ℕ}, ∀ (x7 : Port x5 (Fin x6)), ∀ (x8 : x5), @And (@LE.le ℝ _ 0 (Int.cast ((fun s => Nat.cast (x7.get s).val) x8))) (@LT.lt ℝ _ (Int.cast ((fun s => Nat.cast (x7.get s).val) x8)) (Nat.cast x6)) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      have q18 := @hintCast._proof_1 ℝ Real.instIntCast (ieval (hpNode x) s)
      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q4 i)) q6 q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q41 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2 (q11.run i)) (Fin (q4 (q11.run i)))) (q13 : Rep q11.stage x q12) =>
        have q39 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → q2 (q11.run (q14.run i))) (q16 : Rep q14.stage s q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℝ 0) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q14.run i)))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q11) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q11.run (q14.run i))) q19 (Rep.reidx (Rep.reidx q5 q11) q14) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) _ x _ (fun i => q12 (q14.run i)) q20 (Rep.reidx q13 q14) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpNode._proof_1 S m x) _ q21 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q19 (@Transfer.tr_std q14.stage Type ℤ) :); have q24 := (@Transfer.Prog.models_push q14.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) (fixed ℤ)) (hpNode x) (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q14.run i))⟩, ℤ⟩) (fun i s => Nat.cast ((q12 (q14.run i)).get s).val) q23 q22 :); have q25 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) S _ s _ q15 q24 q16 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed ℤ) (hpNode x) s) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval (hpNode x) s) _
        (fun i => Nat.cast ((q12 (q14.run i)).get (q15 i)).val) (@Transfer.Prog.models_empty q14.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (ieval (hpNode x) s)) _ (fun i => Int.cast (Nat.cast
        ((q12 (q14.run i)).get (q15 i)).val)) q17 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q27) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ m _ (fun i => q4 (q11.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q5 q11) q14) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (ieval (hpNode x) s)) _ (fun i => Int.cast (Nat.cast ((q12 (q14.run i)).get (q15 i)).val)) (@Transfer.Prog.models_empty q14.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast m) _ (fun i => Nat.cast (q4 (q11.run (q14.run i)))) q32 q31 :); have q34 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 < ρ.2) _ _ q33 :); have q37 := (fun (q35 : ShelfModel.Sample) => @q0 (q2 (q11.run (q14.run q35))) (q4 (q11.run (q14.run q35))) (q12 (q14.run q35)) (q15 q35) :); have q38 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q29 q34) q37 :); (Transfer.doneBase q14.stage _ q38 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q11) q39 :) :); (Transfer.discharge _ _ (HP S (HFin m)) _ _ q10 q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q45 :)
      exact Transfer.doneClose _ _ q47); clear S m hpNode_bdd x s; intro S m x s); norm_num

lemma Vol.node (hm : Vol m) (x : HP S (HFin m)) : Loads (hpNode x) := by
  intro s; (set_option backward.isDefEq.respectTransparency false in
            let q2 : (Hy ℝ) := hintCast (ieval (hpNode x) s)
            have q3 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
            have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (ScaleSeq.Q 25000000) (ScaleSeq.Q 1000000000) (Tropic.Step.one q5)) (@Iff.refl _) (ScaleSeq.Q_gap q3)
            have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => ScaleSeq.Q 1000000000) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast m) fun h => Tropic.Op.sub q5 (hnatCast m) q2) }) 3
              (Tropic.Op.sub q5 (hnatCast m) q2) 7 rfl rfl
            have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => ScaleSeq.Q 1000000000) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast m) fun h => Tropic.Op.sub q5
              (hnatCast m) q2) }) 1 q2 7 rfl rfl
            have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => ScaleSeq.Q 1000000000) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast m) fun h => Tropic.Op.sub q5 (hnatCast m) q2) }) 2
              (hnatCast m) 7 rfl rfl
            have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q5 (hnatCast m) q2)
            have q12 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q11)
            have q15 := fun (q13 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (hnatCast m) q2)) => Iff.mp (Tropic.Op.ltNot q5 q2 (hnatCast m)) (@And.right _ _ (@hpNode_bdd S m x s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2)
              (@Tropic.Step.sign_cover q5 _ q13))
            have q16 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q8 (Classical.byContradiction q15)
            have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => ScaleSeq.Q 1000000000) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast m) fun h => Tropic.Op.sub q5 (hnatCast m) q2) }) 0
              (ScaleSeq.Q 1000000000) 7 rfl rfl
            have q29 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => ScaleSeq.Q 1000000000) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast m) fun h => Tropic.Op.sub q5 (hnatCast m) q2) })
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
            have q31 := fun (q1 : ¬Grow pasFuel q2 pencilWidth) => have q21 := (fun (q18 : Tropic.Good q5 true true q2) => have q19 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ (@hpNode_bdd S m x s)) q18 :); (Tropic.Step.cmp_z q5
              (ScaleSeq.Q 25000000) q2 (ScaleSeq.Q 1000000000) q1 q19 :) :); have q23 := (fun (q7 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast m)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q7) (Tropic.Pack.spot (Nat.pow 7 3)) q16 :); (Tropic.Lin.finish q5
              ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => ScaleSeq.Q 1000000000) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast m) fun h => Tropic.Op.sub q5 (hnatCast m) q2) }) true q2 true (Tropic.Pack.spot
              (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q21 :) :);
              have q24 := (Tropic.Step.cmp_z q5 (ScaleSeq.Q 25000000) q2 (ScaleSeq.Q 1000000000) q1 :); have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q24 :);
              have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q26 hm q25 (Tropic.Mag.rootMark q5 (ScaleSeq.Q 25000000)) :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ q9 _ _ q10
              (Classical.byContradiction q23) q24 (@Tropic.Mag.twoMark q5 _)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q9 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
            exact Classical.byContradiction q31)

lemma loads_tickMany {z : S ⟶ᵢ fixed ℝ} (hz : ∀ s, z s ≼ₐ[pasFuel] 1) :
    Loads (tickMany z) := by
  intro s; rw [tickMany_apply]; (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := ieval z s
                                 let q3 : (Hy ℝ) := hintCast (ticks q2)
                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                 let q7 := Tropic.Step.one q6
                                 have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                 let q11 := ScaleSeq.Q 10000000
                                 let q12 := Tropic.Step.zero q6
                                 have q14 := fun (q10 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q12 q11) (@And.left _ _ (@ScaleSeq.Q_large _))
                                   (Tropic.Step.of_zero q6 q11 true q10)
                                 let q15 := Igneous.expU 5119
                                 let q16 := q11 ^ 22
                                 let q17 := ScaleSeq.Q 1000000000
                                 let q18 := pencilWidth * q16
                                 let q19 := Tropic.Op.inv q6 q18
                                 let q20 := shearBase / q18
                                 let q21 : (Hy ℝ) := hintCast drive
                                 let q22 := Tropic.Op.sub q6 q21 q20
                                 let q23 := ScaleSeq.Q 25000000
                                 let q24 := q2 / tick
                                 let q25 := Tropic.Op.inv q6 q15
                                 let q26 := q21 / shearBase
                                 let q27 := Tropic.Op.sub q6 q3 q24
                                 let q28 : (Tropic.Basis q6) := { base := 119, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q15) fun h => q11)) (Tropic.fork q6 4
                                                                    (Tropic.fork q6 3 (fun h => q16) fun h => q17) (Tropic.fork q6 5 (fun h => q18) fun h => q19))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q20) (Tropic.fork q6 8
                                                                    (fun h => Tropic.Step.cost q6 q11) fun h => Tropic.Step.cost q6 q17)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q22) fun h => q23) (Tropic.fork q6 12 (fun h =>
                                                                    Tropic.Step.cost q6 q23) fun h => ScaleSeq.Q 1000000000000)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6
                                   (ScaleSeq.Q 1000000000000)) (Tropic.fork q6 15 (fun h => q21) fun h => q3)) (Tropic.fork q6 18 (Tropic.fork q6 17 (fun h => q2) fun h => tick) (Tropic.fork q6 19 (fun h => Tropic.Op.inv q6 tick) fun h =>
                                   q24))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q25) fun h => q26) (Tropic.fork q6 23 (fun h => q27) fun h => q24 - 1)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h =>
                                   Tropic.Op.sub q6 (q24 - 1) q3) fun h => Tropic.Op.sub q6 tick q26) (Tropic.fork q6 27 (fun h => q20 - 1) fun h => Tropic.Op.sub q6 (q20 - 1) q21)))) }
                                 have q29 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q28 2 q11 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 3 q16 119 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q16) q14
                                 let q30 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (ScaleSeq.Q 1000000000000) q11) q23) q17
                                 have q31 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
                                 have q32 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q17 q7) (@Iff.refl _) (ScaleSeq.Q_gap q31)
                                 have q36 := fun (q33 : Tropic.Good q6 false false q16) => have q34 := (Tropic.Step.of_zero q6 q11 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q11 q16 21 (@Eq.refl (Obj.El (fixed ℝ)) q16)) q33) :);
                                   (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q12 q11) (@And.left _ _ (@ScaleSeq.Q_large _)) q34 :)
                                 have q37 := Tropic.Step.prod_nz q6 q17 q16 q18 rfl (Tropic.Step.cmp_z _ _ _ _ q32) q36
                                 have q38 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q28 4 q17 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 3 q16 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q18 119 rfl rfl) rfl q37
                                 have q39 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q29) _ (Tropic.Mag.ofUnit _ _ q30 _ q38)
                                 have q40 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q28 5 q18 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 6 q19 119 rfl rfl) rfl q37
                                 have q45 := fun (q41 : Tropic.Good q6 false false q15) => have q42 := (Iff.mpr (Tropic.Step.inv_good q6 q15 q25 rfl false false) q41 :); have q43 := (Iff.mp (Tropic.Step.inv_good q6 q15 q25 rfl true true)
                                   (Tropic.Step.of_zero _ _ true q42) :); (@Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q12 q15) (@And.left _ _ (@Igneous.expU_large _)) q43 :)
                                 have q48 := fun (q46 : Tropic.Good q6 false false q19) => Tropic.Step.prod_nz q6 q17 q16 q18 rfl (Tropic.Step.cmp_z _ _ _ _ q32) q36 (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q18 q19 rfl _ _) q46)
                                 have q49 := Tropic.Step.prod_nz q6 q15 q19 q20 (Tropic.Op.divRow q6 q15 q18) q45 q48
                                 have q50 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q28 1 q15 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 6 q19 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 7 q20 119 rfl rfl)
                                   (Tropic.Op.divRow q6 q15 q18) q49
                                 have q51 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q50)
                                 have q52 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q30 _ q23 (@Tropic.Mag.leftMark q6 q30 _ q17 (@Tropic.Mag.rootMark q6 q30)))
                                 have q53 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q28 8 _ 119 rfl rfl) q52
                                 have q54 := Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.times _ _ _ _ q53 22)
                                 have q55 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q40) _ q54
                                 have q56 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q28 9 _ 119 rfl rfl) (@Tropic.Mag.rightMark q6 q30 _ q17 (@Tropic.Mag.rootMark q6 q30))
                                 have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q28 q30 _ (@Tropic.Mag.weak q6 q28 q30 _ q11 _ (Tropic.spot_intro q6 q28 2 q11 119 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 8 _ 119 rfl rfl)
                                   (@Tropic.Step.cost_lb q6 q11) q14 (@Tropic.Mag.twoMark q6 q30)) 22) _ q56
                                 let q59 := Tropic.Step.two q6
                                 have q60 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q22 _ (Tropic.spot_intro q6 q28 10 q22 119 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 7 q20 119 rfl rfl) q21 _
                                   (@Tropic.spot_intro q6 q28 15 q21 119 rfl rfl) (@Tropic.Op.subRow q6 q21 q20)))
                                 have q66 := fun (q64 : Tropic.Good q6 false false q25) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q12 q15) (@And.left _ _ (@Igneous.expU_large _)) (@Iff.mp _ _
                                   (Tropic.Step.inv_good q6 q15 q25 rfl true true) (@Tropic.Step.of_zero q6 q25 _ q64))
                                 have q69 := fun (q67 : ¬Tropic.Good q6 true false q25) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q12 q15) (@And.left _ _ (@Igneous.expU_large _)) (@Iff.mp _ _
                                   (Tropic.Step.inv_good q6 q15 q25 rfl true true) (@Tropic.Step.sign_cover q6 q25 q67))
                                 have q72 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 26 _ 119 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 22 q26 119 rfl rfl) _ _
                                   (@Tropic.spot_intro q6 q28 18 _ 119 rfl rfl) (@Tropic.Op.subRow q6 _ q26)))
                                 have q74 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl)
                                 let q75 := Tropic.Mag.join q6 q23 q11
                                 have q76 := Tropic.Mag.ofUnit _ _ q75 _ (Tropic.Mag.negUnit _ _ _ q74)
                                 have q79 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q27 _ (@Tropic.spot_intro q6 q28 23 q27 119 rfl rfl) q24 _
                                   (@Tropic.spot_intro q6 q28 20 q24 119 rfl rfl) q3 _ (Tropic.spot_intro q6 q28 16 q3 119 rfl rfl) (@Tropic.Op.subRow q6 q3 q24)))
                                 have q82 := Tropic.Mag.strong _ _ q23 _ _ _ (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 4 q17 119 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@ScaleSeq.Q_large _))) q9
                                 have q85 := Tropic.spot_intro q6 q28 24 (q24 - 1) 119 rfl rfl
                                 have q86 := Tropic.Lin.radd _ _ _ _ q85 _ _ (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 20 q24 119 rfl rfl) (Tropic.Op.subRow q6 q24 q7)
                                 have q87 := Tropic.Lin.rzPlus _ _ _ q86 _ (@Tropic.Lin.rzPlus q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 25 _ 119 rfl rfl) q3 _ (Tropic.spot_intro q6 q28 16 q3 119 rfl rfl) _ _ q85
                                   (@Tropic.Op.subRow q6 _ q3)) _ (@Tropic.Lin.radd q6 q28 q27 _ (Tropic.spot_intro q6 q28 23 q27 119 rfl rfl) q24 _ (Tropic.spot_intro q6 q28 20 q24 119 rfl rfl) q3 _
                                   (Tropic.spot_intro q6 q28 16 q3 119 rfl rfl) (@Tropic.Op.subRow q6 q3 q24)))
                                 have q89 := Tropic.spot_intro q6 q28 25 (Tropic.Op.sub q6 (q24 - 1) q3) 119 rfl rfl
                                 have q90 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (q24 - 1) q3)) (Tropic.Op.leSub q6 (q24 - 1) q3) (@And.left _ _ (@ticks_round q2))
                                 have q111 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q75)
                                 have q113 := Tropic.spot_intro q6 q28 19 (Tropic.Op.inv q6 tick) 119 rfl rfl
                                 have q115 := Tropic.Step.inv_good q6 tick (Tropic.Op.inv q6 tick) rfl false false
                                 have q122 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q28 1 q15 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 21 q25 119 rfl rfl) rfl q45
                                 have q127 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q75)
                                 have q128 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q28 8 _ 119 rfl rfl) q127
                                 have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 q75 _ (Tropic.Mag.negUnit _ _ _ q50)) _ (Tropic.Mag.times _ _ _ _ q128 22)
                                 have q130 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q28 q75 _ (@Tropic.Mag.ofUnit q6 q28 q75 _ q38) _ (@Tropic.Mag.ofUnit q6 q28 q75 _ q40)) _ q129
                                 have q136 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q28 12 _ 119 rfl rfl) q111
                                 have q137 := @Nat.le_of_ble_eq_true (Nat.succ 10000000) 25000000 rfl
                                 have q138 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q23 q7) (@Iff.refl _) (ScaleSeq.Q_gap q137)
                                 have q139 := Tropic.Mag.weak _ _ _ q59 _ _ (Tropic.spot_intro q6 q28 11 q23 119 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 12 _ 119 rfl rfl) (Tropic.Step.cost_lb q6 q23) (Tropic.Step.cmp_z _ _ _ _ q138)
                                   (Tropic.Mag.twoMark q6 q75)
                                 have q140 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q75 _ q74) _ (Tropic.Mag.plus _ _ _ _ q136 _ q139)
                                 have q141 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 119 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 12)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 119 11))))))) 119 rfl rfl
                                 have q142 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 11 q23 119 rfl rfl) q138 q9 _ q140 q141
                                 have q146 := Tropic.spot_intro q6 q28 26 (Tropic.Op.sub q6 tick q26) 119 rfl rfl
                                 have q147 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q26) tick_def)
                                 have q162 := fun (q160 : ¬Tropic.Good q6 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q12 q17) (@And.left _ _ (@ScaleSeq.Q_large _))
                                   (Tropic.Step.sign_cover _ _ q160)
                                 have q163 := Tropic.Step.prod_sign q6 q17 q16 q18 rfl false false (Classical.byContradiction q162) (Tropic.Step.pow_even q6 q11 q16 11 rfl)
                                 have q164 := Iff.mpr (Tropic.Step.inv_good q6 q18 q19 rfl true false) q163
                                 have q165 := Tropic.Step.prod_sign q6 q15 q19 q20 (Tropic.Op.divRow q6 q15 q18) false false (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q15 q25 rfl _ _) (Classical.byContradiction q69)) q164
                                 have q167 := fun (q159 : Tropic.Good q6 true true q20) => Tropic.Step.prod_nz q6 q15 q19 q20 (Tropic.Op.divRow q6 q15 q18) q45 q48 (Tropic.Step.sign_zero _ _ q165 q159)
                                 have q172 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 27 _ 119 rfl rfl) q7 _ (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) q20 _
                                   (Tropic.spot_intro q6 q28 7 q20 119 rfl rfl) (@Tropic.Op.subRow q6 q20 q7)) _ (@Tropic.Lin.rzPlus q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 28 _ 119 rfl rfl) q21 _
                                   (Tropic.spot_intro q6 q28 15 q21 119 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 27 _ 119 rfl rfl) (@Tropic.Op.subRow q6 _ q21)) _ (@Tropic.Lin.radd q6 q28 q22 _
                                   (Tropic.spot_intro q6 q28 10 q22 119 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 7 q20 119 rfl rfl) q21 _ (Tropic.spot_intro q6 q28 15 q21 119 rfl rfl) (@Tropic.Op.subRow q6 q21 q20)))
                                 have q174 := Tropic.spot_intro q6 q28 28 (Tropic.Op.sub q6 (q20 - 1) q21) 119 rfl rfl
                                 have q175 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (q20 - 1) q21)) (@Tropic.Op.leSub q6 _ q21) (@And.left _ _ drive_round)
                                 have q188 := @Iff.mp _ (¬Tropic.Cmp q6 (ScaleSeq.Q 1000000000000) q15 q7) (@Iff.refl _) (@And.right _ _ (@Igneous.expU_large _))
                                 have q189 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 119 2)) 22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 119 4)) (Tropic.Pack.spot (Nat.pow 119 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 5)) (Tropic.Pack.spot
                                   (Nat.pow 119 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 1)) (Tropic.Pack.spot (Nat.pow 119 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 119 7))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 8))) 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 119 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 2)))) 22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 9))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 7)))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 119 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 10))))))))) 119 rfl rfl
                                 have q191 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q28 12 _ 119 rfl rfl) (@Tropic.Mag.rightMark q6 q30 _ q23 (@Tropic.Mag.leftMark q6 q30 _ q17 (@Tropic.Mag.rootMark q6 q30)))
                                 have q192 := Tropic.Mag.plus _ _ _ _ q191 _ (@Tropic.Mag.weak q6 q28 q30 q59 q23 _ (Tropic.spot_intro q6 q28 11 q23 119 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 12 _ 119 rfl rfl) (Tropic.Step.cost_lb q6 q23)
                                   (Tropic.Step.cmp_z _ _ _ _ q138) (Tropic.Mag.twoMark q6 q30))
                                 have q193 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q74) _ q192
                                 have q194 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 11 q23 119 rfl rfl) q138 q9 _ q193 q141
                                 have q195 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q74) _ (@Tropic.Mag.plus q6 q28 q30 _ q56 _ (@Tropic.Mag.weak q6 q28 q30 q59 q17 _ (Tropic.spot_intro q6 q28 4 q17 119 rfl rfl) _ _
                                   (@Tropic.spot_intro q6 q28 9 _ 119 rfl rfl) (@Tropic.Step.cost_lb q6 q17) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q6 q30)))
                                 have q196 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 4 q17 119 rfl rfl) q32 q9 _ q195 (@Tropic.checked q6 q28 _ 119 rfl rfl)
                                 have q198 := Tropic.spot_intro q6 q28 13 (ScaleSeq.Q 1000000000000) 119 rfl rfl
                                 have q199 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q30 _ q23 (@Tropic.Mag.leftMark q6 q30 _ q17 (@Tropic.Mag.rootMark q6 q30)))
                                 have q200 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q28 14 _ 119 rfl rfl) q199
                                 have q201 := Tropic.Step.cost_lb q6 (ScaleSeq.Q 1000000000000)
                                 have q202 := @Nat.le_of_ble_eq_true (Nat.succ 1000000000) 1000000000000 rfl
                                 have q203 := @Iff.mp _ (¬Tropic.Cmp q6 q17 (ScaleSeq.Q 1000000000000) q7) (@Iff.refl _) (ScaleSeq.Q_gap q202)
                                 have q204 := Tropic.Mag.weak _ _ _ q59 _ _ q198 _ _ (@Tropic.spot_intro q6 q28 14 _ 119 rfl rfl) q201 (Tropic.Step.cmp_z _ _ _ _ q203) (Tropic.Mag.twoMark q6 q30)
                                 have q205 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q74) _ (Tropic.Mag.plus _ _ _ _ q200 _ q204)
                                 have q206 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 119 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 14)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 119 13))))))) 119 rfl rfl
                                 have q207 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) _ _ q198 q203 q9 _ q205 q206
                                 have q209 := fun (q1 : ¬Grow pasFuel q3 pencilWidth) => have q103 := (fun (q81 : Tropic.Cmp q6 q59 q3 q27) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 16 q3 119 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q28 23 q27 119 rfl rfl) q81 (Tropic.Step.cmp_z q6 q23 q3 q17 q1) (Tropic.Mag.twoMark q6 q23) :); have q96 := (fun (q93 : Tropic.Good q6 true false q27) =>
                                   have q94 := (Tropic.Step.sign_zero _ _ q93 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q3 q24) (@And.right _ _ (@ticks_round q2))) :); (Tropic.Step.cmp_link _ _ _ _ q81
                                   (Tropic.Step.cmp_z q6 q23 q3 q17 q1) q94 :) :); have q98 := (fun (q84 : ¬Tropic.Cmp q6 q59 q27 q7) => have q88 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) q84 :);
                                   have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 0))) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 25))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q89 q90) :);
                                   have q92 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q87) _ q91 :); (Tropic.Lin.finish q6 q28 true q27 false (Tropic.Pack.spot (Nat.pow 119 23))
                                   (Tropic.spot_intro q6 q28 23 q27 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 24)) (Tropic.Pack.spot (Nat.pow 119 0)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 25)) (Tropic.Pack.spot (Nat.pow 119 16))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 119 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 23)) (Tropic.Pack.spot (Nat.pow 119 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 16))))))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 25))))) q92 0 (@Tropic.checked q6 q28 _ 119 rfl rfl) q96 :) :);
                                   have q99 := (Tropic.Step.cmp_link _ _ _ _ q81 (Tropic.Step.cmp_z q6 q23 q3 q17 q1) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 23 q27 119 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) (Classical.byContradiction q98) q99 (Tropic.Mag.twoMark q6 q23) :); have q101 := (Tropic.Mag.plus _ _ _ _ q82 _ (Tropic.Mag.plus _ _ _ _ q83 _ q100) :);
                                   have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 4 q17 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 16 q3 119 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q32) _ q101
                                   (@Tropic.checked q6 q28 _ 119 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :) :); have q104 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q28 23 q27 119 rfl rfl) q103 :); have q107 := (fun
                                   (q78 : ¬Tropic.Cmp q6 q59 q3 q24) => have q80 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q28 20 q24 119 rfl rfl) q78 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                   (Nat.pow 119 20)) q80 (Tropic.Pack.spot (Nat.pow 119 23)) q104 :); (Tropic.Lin.finish q6 q28 false q3 false (Tropic.Pack.spot (Nat.pow 119 16)) (Tropic.spot_intro q6 q28 16 q3 119 rfl rfl)
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 23)) (Tropic.Pack.spot (Nat.pow 119 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 16)))))
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 20)) (Tropic.Pack.spot (Nat.pow 119 23)))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q105) 0 (@Tropic.checked q6 q28 _ 119 rfl rfl)
                                   (Tropic.Step.cmp_z q6 q23 q3 q17 q1) :) :); have q110 := (fun (q77 : Tropic.Good q6 false false q2) => have q108 := (Tropic.Step.prod_left q6 q2 (Tropic.Op.inv q6 tick) q24
                                   (Tropic.Op.divRow q6 q2 tick) q77 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q107) (Tropic.Step.cmp_z q6 q23 q3 q17 q1) q108 :) :); have q112 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q28 17 q2 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) (hz s) q110 q111 :); have q118 := (fun (q114 : Tropic.Good q6 false false tick) =>
                                   have q116 := (Tropic.Step.prod_right _ q2 _ q24 (Tropic.Op.divRow q6 q2 tick) (Iff.mpr q115 q114) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q107)
                                   (Tropic.Step.cmp_z q6 q23 q3 q17 q1) q116 :) :); have q119 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q28 18 tick 119 rfl rfl) _ _ q113 rfl q118 :); have q120 := (Tropic.Mag.ofUnit _ _ q75 _
                                   (Tropic.Mag.negUnit _ _ _ q119) :); have q121 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q112 _ q120) :); have q123 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 q75 _
                                   (@Tropic.Mag.ofMul q6 q28 q2 _ (Tropic.spot_intro q6 q28 17 q2 119 rfl rfl) _ _ q113 q24 _ (Tropic.spot_intro q6 q28 20 q24 119 rfl rfl) (Tropic.Op.divRow q6 q2 tick) (@Tropic.Step.cmp_link q6 q59 q3 q24
                                   (Classical.byContradiction q107) (Tropic.Step.cmp_z q6 q23 q3 q17 q1)))) _ (Tropic.Mag.ofUnit _ _ q75 _ q122) :); have q155 := (fun (q61 : Tropic.Promo q6 true q20 q21) =>
                                   have q63 := (Tropic.Step.cmp_link _ q59 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) q49 :); have q124 := (Tropic.Mag.ofUnit _ _ q75 _ (@Tropic.Mag.negUnit q6 q28 _ (@Tropic.Mag.ofMul q6 q28 q21 _
                                   (Tropic.spot_intro q6 q28 15 q21 119 rfl rfl) q25 _ (Tropic.spot_intro q6 q28 21 q25 119 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 22 q26 119 rfl rfl) (Tropic.Op.divRow q6 q21 q15)
                                   (@Tropic.Step.prod_nz q6 q21 q25 q26 (Tropic.Op.divRow q6 q21 q15) q63 q66))) :); have q125 := (Tropic.Mag.plus _ _ _ _ q124 _ (@Tropic.Mag.ofUnit q6 q28 q75 _ q29) :);
                                   have q126 := (Tropic.Mag.plus _ _ _ _ q121 _ (Tropic.Mag.plus _ _ _ _ q123 _ q125) :); have q131 := (Tropic.Mag.weak _ _ _ q59 _ _ (Tropic.spot_intro q6 q28 7 q20 119 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q28 15 q21 119 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q61) q49 (Tropic.Mag.twoMark q6 q75) :); have q132 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q28 q75 _
                                   (@Tropic.Mag.weak q6 q28 q75 q59 q11 _ (Tropic.spot_intro q6 q28 2 q11 119 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 8 _ 119 rfl rfl) (@Tropic.Step.cost_lb q6 q11) q14
                                   (@Tropic.Mag.twoMark q6 q75)) 22) _ q131 :); have q144 := (fun (q73 : Tropic.Promo q6 true q26 tick) => have q133 := (Tropic.Mag.plus _ _ _ _ q132 _ (@Tropic.Mag.plus q6 q28 q75 _
                                   (@Tropic.Mag.weak q6 q28 q75 q59 q3 _ (Tropic.spot_intro q6 q28 16 q3 119 rfl rfl) q24 _ (Tropic.spot_intro q6 q28 20 q24 119 rfl rfl) (Classical.byContradiction q107) (Tropic.Step.cmp_z q6 q23 q3 q17 q1)
                                   (Tropic.Mag.twoMark q6 q75)) _ (@Tropic.Mag.weak q6 q28 q75 q59 q26 _ (Tropic.spot_intro q6 q28 22 q26 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 18 tick 119 rfl rfl)
                                   (@Tropic.Step.promo_cmp q6 q26 _ _ q73) (@Tropic.Step.prod_nz q6 q21 q25 q26 (Tropic.Op.divRow q6 q21 q15) q63 q66) (Tropic.Mag.twoMark q6 q75))) :); have q134 := (Tropic.Mag.plus _ _ _ _ q126 _
                                   (Tropic.Mag.plus _ _ _ _ q130 _ q133) :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 4 q17 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 16 q3 119 rfl rfl) q1
                                   (Tropic.Step.cmp_z _ _ _ _ q32) _ q134 (@Tropic.checked q6 q28 _ 119 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q135 q142) :) :); have q145 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q28 18 tick 119 rfl rfl) q144 :); have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 18))) q145 (Tropic.Pack.spot (Nat.pow 119 26))
                                   (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q146 q147) :); have q150 := (fun (q71 : ¬Tropic.Good q6 true true q26) => Tropic.Lin.finish q6 q28 true q26 true (Tropic.Pack.spot (Nat.pow 119 22))
                                   (Tropic.spot_intro q6 q28 22 q26 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 26)) (Tropic.Pack.spot (Nat.pow 119 22)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 18))) (Tropic.Pack.spot (Nat.pow 119 26))))
                                   (Tropic.Lin.plus _ _ _ _ _ q72 _ q148) 0 (@Tropic.checked q6 q28 _ 119 rfl rfl) q71 :); have q153 := (fun (q62 : Tropic.Good q6 true false q21) => have q70 := (Tropic.Step.prod_sign q6 q21 q25 q26
                                   (Tropic.Op.divRow q6 q21 q15) false false q62 (Classical.byContradiction q69) :); have q151 := (Tropic.Step.sign_zero _ _ q70 (Classical.byContradiction q150) :); (Tropic.Step.prod_nz _ q21 _ _
                                   (Tropic.Op.divRow q6 q21 q15) q63 q66 q151 :) :); (Tropic.Step.promo_sign _ _ _ _ q61 (Tropic.Step.sign_cover _ _ q153) :) :); have q156 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q28 15 q21 119 rfl rfl) q155 :); have q169 := (fun (q58 : ¬Tropic.Cmp q6 q59 q20 q22) => have q157 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                   (Tropic.spot_intro q6 q28 10 q22 119 rfl rfl) q58 :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 15))) q156 (Tropic.Pack.spot (Nat.pow 119 10)) q157 :);
                                   (Tropic.Lin.finish q6 q28 true q20 true (Tropic.Pack.spot (Nat.pow 119 7)) (Tropic.spot_intro q6 q28 7 q20 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 119 10)) (Tropic.Pack.spot (Nat.pow 119 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 15)))
                                   (Tropic.Pack.spot (Nat.pow 119 10)))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q158) 0 (@Tropic.checked q6 q28 _ 119 rfl rfl) q167 :) :); have q170 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q28 7 q20 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 10 q22 119 rfl rfl) (Classical.byContradiction q169) q49 (Tropic.Mag.twoMark q6 q30) :); have q181 := (fun
                                   (q178 : Tropic.Good q6 true false q22) => have q179 := (Tropic.Step.sign_zero _ _ q178 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q21 q20) (@And.right _ _ drive_round)) :); (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q169) q49 q179 :) :); have q183 := (fun (q171 : ¬Tropic.Cmp q6 q59 q22 q7) => have q173 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                   (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) q171 :); have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 0))) q173 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 28)))
                                   (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q174 q175) :); have q177 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q172) _ q176 :); (Tropic.Lin.finish q6 q28 true q22 false (Tropic.Pack.spot
                                   (Nat.pow 119 10)) (Tropic.spot_intro q6 q28 10 q22 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 27)) (Tropic.Pack.spot
                                   (Nat.pow 119 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 28)) (Tropic.Pack.spot (Nat.pow 119 15)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 10)) (Tropic.Pack.spot (Nat.pow 119 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 119 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 28))))) q177 0
                                   (@Tropic.checked q6 q28 _ 119 rfl rfl) q181 :) :); have q184 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q169) q49 :); have q185 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q28 10 q22 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) (Classical.byContradiction q183) q184 (Tropic.Mag.twoMark q6 q30) :); have q186 := (Tropic.Mag.plus _ _ _ _
                                   (@Tropic.Mag.weak q6 q28 q30 _ q17 _ (Tropic.spot_intro q6 q28 4 q17 119 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 9 _ 119 rfl rfl) (@Tropic.Step.cost_lb q6 q17) (Tropic.Step.cmp_z _ _ _ _ q32)
                                   (@Tropic.Mag.twoMark q6 q30)) _ (Tropic.Mag.plus _ _ _ _ q170 _ q185) :); have q187 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q55) _ (Tropic.Mag.plus _ _ _ _ q57 _ q186) :);
                                   have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q7 119 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q15 119 rfl rfl) q188 q9 _ q187 q189 :); have q197 := (Tropic.Mag.joinOut _ _ _ _
                                   (Tropic.Mag.joinOut _ _ _ _ q190 q194) q196 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q197 q207) :)
                                 exact Classical.byContradiction q209)

example {z : S ⟶ᵢ fixed ℤ} (hz : Loads z) : LoadsRaw (-(drive • z)) := hz.driven.neg


lemma zHt_inf [hs : HFinite S] [ha : HFinite A] (x : HP S A) (P : zMat A) :
    zHt (hpInf x P) ≤ zHt P := by
  (suffices q0 : ∀ {S : Type} [hs : Finite S] {A : Type} [ha : Finite A] (x : Port S A) (P : Matrix A A ℤ), zHeight (Port.infM x P) ≤ zHeight P from (by
      set_option backward.isDefEq.respectTransparency false in
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q45 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q43 := (fun (q7 : ShelfModel.Sample → Type)
        (q8 : Rep q5.stage A q7) => have q9 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ q7 (@Transfer.Prog.models_empty _) q8)) :); have q42 := (fun
        (q10 : Reidx q5.stage) (q11 : ∀ (i : ShelfModel.Sample), Finite (q7 (q10.run i))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q7 (q10.run i)) q12 (Rep.reidx q8 q10) :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q13 :); have q41 := (fun (q15 : Reidx q10.stage) (q16 : (i : ShelfModel.Sample) → Port (q2 (q5.run (q10.run (q15.run i)))) (q7 (q10.run (q15.run i))))
        (q17 : Rep q15.stage x q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q7 (q10.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
        (Rep.reidx q8 q10) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q7 (q10.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q8 q10) q15) :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q19 :); have q40 := (fun (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → Matrix (q7 (q10.run (q15.run (q21.run i)))) (q7 (q10.run (q15.run
        (q21.run i)))) ℤ) (q23 : Rep q21.stage P q22) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q15) q21 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2
        (q5.run (q10.run (q15.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q7 (q10.run (q15.run (q21.run i)))) q25
        (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q15) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q16 (q21.run i)) q26 (@Rep.reidx _ _ _ x q16 q17 q21) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (zMat A) _ P _ q22 q27 q23 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpInf._proof_1 S A x P) _ q28 :);
        have q30 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (hpInf x P) (fun i =>
        ⟨PUnit.unit, q2 (q5.run (q10.run (q15.run (q21.run i))))⟩) (fun i => Port.infM (q16 (q21.run i)) (q22 i)) q25 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@zHt._proof_1 S (hpInf x P)) _ q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (zHt (hpInf x P)) _ (fun i => zHeight (Port.infM (q16 (q21.run i)) (q22 i))) (@Transfer.Prog.models_empty q21.stage) q31 :);
        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@zHt._proof_1 A P) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ q22 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q10) q15) q21)) q23) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (zHt P) _ (fun i => zHeight (q22 i)) q32 q33 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :);
        have q38 := (fun (q36 : ShelfModel.Sample) => @q0 _ (q6 (q10.run (q15.run (q21.run q36)))) _ (q11 (q15.run (q21.run q36))) (q16 (q21.run q36)) (q22 q36) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q35 q38) :) :);
        (Transfer.discharge _ _ (zMat A) _ _ q20 q40 :) :); (Transfer.discharge _ _ (HP S A) _ _ q14 q41 :) :); (Transfer.dischargeProof _ _ _ ha _ q9 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage
        (Type 1) Type) q43 :) :); (Transfer.dischargeProof _ _ _ hs _ q4 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :)
      exact Transfer.doneClose _ _ q48); clear S A zHt_inf hs ha x P; intro S hs A ha x P)
  let := Fintype.ofFinite S
  let := Fintype.ofFinite A
  exact zHeight_infM x P

lemma LoadsMat.inf [HFinite S] [HFinite A] (x : HP S A) {P : zMat A}
    (hP : LoadsMat P) : LoadsMat (hpInf x P) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (ScaleSeq.Q 25000000) (ScaleSeq.Q 1000000000) (Tropic.Step.one q4)) (@Iff.refl _) (ScaleSeq.Q_gap q2)
   let q7 := zHt (hpInf x P)
   have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) fun h => q7) (Tropic.fork q4 2 (fun h => zHt P) fun h => Tropic.Op.sub q4 q7 (zHt P)) }) 2 (zHt P) 7 rfl rfl
   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) fun h => q7) (Tropic.fork q4 2 (fun h => zHt P) fun h => Tropic.Op.sub q4 q7 (zHt P)) }) 3 (Tropic.Op.sub q4 q7
     (zHt P)) 7 rfl rfl
   have q10 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (zHt P))) (Tropic.Op.leSub q4 q7 (zHt P)) (@zHt_inf _ _ qi1 qi2 x P)
   have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) fun h => q7) (Tropic.fork q4 2 (fun h => zHt P) fun h => Tropic.Op.sub q4 q7 (zHt P)) }) 0
     (ScaleSeq.Q 1000000000) 7 rfl rfl
   have q25 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) fun h => q7) (Tropic.fork q4 2 (fun h => zHt P) fun h => Tropic.Op.sub q4 q7 (zHt P)) }) 1 q7 7 rfl rfl
   have q26 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) fun h => q7) (Tropic.fork q4 2 (fun h => zHt P) fun h => Tropic.Op.sub q4 q7 (zHt P)) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q28 := fun (q1 : ¬LoadsMat (hpInf x P)) => have q16 := (fun (q13 : Tropic.Good q4 true true q7) => have q14 := (Tropic.Step.sign_zero q4 q7 (@zHt_nonneg S (hpInf x P)) q13 :); (Tropic.Step.cmp_z q4 (ScaleSeq.Q 25000000) q7
     (ScaleSeq.Q 1000000000) q1 q14 :) :); have q18 := (fun (q6 : ¬Tropic.Promo q4 true q7 (zHt P)) => have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q8 q6)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q10) :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q7 _ (@Tropic.Lin.radd q4 _ _ _
     (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q7 _ (@Tropic.spot_intro q4 _ 1 q7 7 rfl rfl) (@Tropic.Op.subRow q4 q7 _))) _ q11 :); (Tropic.Lin.finish q4
     ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) fun h => q7) (Tropic.fork q4 2 (fun h => zHt P) fun h => Tropic.Op.sub q4 q7 (zHt P)) }) true q7 true (Tropic.Pack.spot (Nat.pow 7 1))
     (@Tropic.spot_intro q4 _ 1 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q12 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :) :); have q19 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q18) :); have q20 := (Tropic.Step.cmp_z q4 (ScaleSeq.Q 25000000) q7 (ScaleSeq.Q 1000000000) q1 :); have q21 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q19 q20 :);
     have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q22 hP q21 (Tropic.Mag.rootMark q4 (ScaleSeq.Q 25000000)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ _ _ q7 _
     (@Tropic.spot_intro q4 _ 1 q7 7 rfl rfl) _ _ q8 q19 q20 (@Tropic.Mag.twoMark q4 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q25 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q24 q26 :); (Tropic.Mag.finish _ _ q27 :)
   exact Classical.byContradiction q28)

lemma LoadsMat.of_limited {P : zMat S} (h : zHt P ≼ 1) : LoadsMat P := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (ScaleSeq.Q 25000000) (ScaleSeq.Q 1000000000) (Tropic.Step.one q4)) (@Iff.refl _) (ScaleSeq.Q_gap q2)
   have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => zHt P) fun h => Tropic.Step.one q4) }) 2 (Tropic.Step.one q4) 7 rfl rfl
   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => zHt P) fun h => Tropic.Step.one q4) }) 0 (ScaleSeq.Q 1000000000) 7 rfl rfl
   have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (ScaleSeq.Q 1000000000) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@ScaleSeq.Q_large _))
   have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => zHt P) fun h => Tropic.Step.one q4) }) 1 (zHt P) 7 rfl rfl
   have q14 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => zHt P) fun h => Tropic.Step.one q4) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q16 := fun (q1 : ¬LoadsMat P) => have q6 := (Tropic.Step.cmp_z q4 (ScaleSeq.Q 25000000) (zHt P) (ScaleSeq.Q 1000000000) q1 :); have q7 := (Tropic.Step.cmp_link q4 (Tropic.Step.two q4) (zHt P) (Tropic.Step.one q4) h q6 :);
     have q11 := (Tropic.Mag.strong _ _ (ScaleSeq.Q 25000000) _ _ _ q8 _ _ q9 q10 q7 :); have q12 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ _ q8 h q6 (Tropic.Mag.twoMark q4
     (ScaleSeq.Q 25000000)) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q13 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ (Tropic.Mag.plus _ _ _ _ q12 _ q11) q14 :); (Tropic.Mag.finish _ _ q15 :)
   exact Classical.byContradiction q16)

variable [HIdx S]

lemma LoadsMat.zero : LoadsMat (0 : zMat S) := by
  apply of_limited; rw [zHt_zero]; (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    have q6 := fun (q1 : @Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 rfl
                                    exact Classical.byContradiction q6)

lemma LoadsMat.one : LoadsMat (1 : zMat S) := by
  apply of_limited; rw [zHt_one]; (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                   have q6 := fun (q1 : @Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 rfl
                                   exact Classical.byContradiction q6)

lemma LoadsMat.neg {P : zMat S} (hP : LoadsMat P) : LoadsMat (-P) := by
  unfold LoadsMat; rw [zHt_neg]; exact hP

lemma LoadsMat.add {P Q : zMat S} (hP : LoadsMat P) (hQ : LoadsMat Q) :
    LoadsMat (P+Q) := by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1
                          have q2 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          let q5 := ScaleSeq.Q 25000000
                          let q6 := Tropic.Step.one q4
                          have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (ScaleSeq.Q 1000000000) q6) (@Iff.refl _) (ScaleSeq.Q_gap q2)
                          let q9 := zHt (P + Q)
                          have q10 := Tropic.Op.subRow q4 (max (zHt P) (zHt Q)) (zHt Q)
                          let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) fun h => q9) (Tropic.fork q4 2 (fun h => zHt Q) (Tropic.fork q4 3 (fun h =>
                                                             Tropic.Op.sub q4 (max (zHt P) (zHt Q)) (zHt Q)) fun h => max (zHt P) (zHt Q)))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q6) fun h => max (zHt P) (zHt Q) + 1)
                            (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 q9 (max (zHt P) (zHt Q) + 1)) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (max (zHt P) (zHt Q)) (zHt P)) fun h => zHt P))) }
                          have q12 := Tropic.spot_intro q4 q11 3 (Tropic.Op.sub q4 (max (zHt P) (zHt Q)) (zHt Q)) 15 rfl rfl
                          have q13 := Tropic.spot_intro q4 q11 4 (max (zHt P) (zHt Q)) 15 rfl rfl
                          have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 2 (zHt Q) 15 rfl rfl) _ _ q13 q10
                          have q15 := Tropic.spot_intro q4 q11 6 (max (zHt P) (zHt Q) + 1) 15 rfl rfl
                          have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q11 5 q6 15 rfl rfl) _ _ q15 rfl
                          have q17 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 7 _ 15 rfl rfl) _ _ q15 q9 _ (@Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) (@Tropic.Op.subRow q4 q9 _))
                          have q18 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q17)
                          let q20 := Tropic.Step.two q4
                          have q21 := Tropic.spot_intro q4 q11 0 (ScaleSeq.Q 1000000000) 15 rfl rfl
                          have q24 := fun (q22 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q22)
                          have q25 := Tropic.Mag.strong _ _ q5 _ _ _ (Tropic.spot_intro q4 q11 5 q6 15 rfl rfl) _ _ q21 q7 q24
                          have q34 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 8 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 9 _ 15 rfl rfl) _ _ q13
                            (@Tropic.Op.subRow q4 _ _)) _ q17)
                          have q44 := Tropic.spot_intro q4 q11 7 (Tropic.Op.sub q4 q9 (max (zHt P) (zHt Q) + 1)) 15 rfl rfl
                          have q45 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q9 (max (zHt P) (zHt Q) + 1))) (Tropic.Op.leSub q4 q9 (max (zHt P) (zHt Q) + 1)) (@zHt_add S qi1 P Q)
                          have q63 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                          have q65 := fun (q1 : ¬LoadsMat (P + Q)) => have q26 := (Tropic.Step.cmp_z q4 q5 q9 (ScaleSeq.Q 1000000000) q1 :); have q29 := (fun (q19 : Tropic.Cmp q4 q20 q9 q6) => have q27 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q6 15 rfl rfl) q19 q26 (Tropic.Mag.twoMark q4 q5) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _
                            (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q7) _ (Tropic.Mag.plus _ _ _ _ q25 _ q27) (@Tropic.checked q4 q11 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :);
                            have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q11 5 q6 15 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q30 :);
                            have q35 := (Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q30 :); have q41 := (fun (q36 : Tropic.Promo q4 true q9 (zHt P)) => have q37 := (Tropic.Step.cmp_link _ q20 _ _
                            (Tropic.Step.promo_cmp _ _ _ _ q36) q26 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 9 (zHt P) 15 rfl rfl) _ _ q21 hP q37 (Tropic.Mag.rootMark q4 q5) :);
                            have q39 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 9 (zHt P) 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q36) q26 (Tropic.Mag.twoMark q4 q5) :);
                            have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q7) _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) (@Tropic.checked q4 q11 _ 15 rfl rfl) :);
                            (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 9 (zHt P) 15 rfl rfl) q41 :); have q51 := (fun (q48 : Tropic.Good q4 true true q9) =>
                            have q49 := (Tropic.Step.sign_zero q4 q9 (@zHt_nonneg S (P + Q)) q48 :); (Tropic.Step.cmp_z q4 q5 q9 (ScaleSeq.Q 1000000000) q1 q49 :) :); have q53 := (fun (q33 : ¬Tropic.Cmp q4 q20 q9 (Tropic.Op.sub q4 (max
                            (zHt P) (zHt Q)) (zHt P))) => have q43 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q4 q11 8 _ 15 rfl rfl) q33 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 15 8))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q44 q45) :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 15 9))) q42 _ q46 :); (Tropic.Lin.finish q4 q11 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot
                            (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q47) 0
                            (@Tropic.checked q4 q11 _ 15 rfl rfl) q51 :) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q26 :); have q55 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q4 (zHt P)
                            (zHt Q) q54) :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q12 q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))
                            (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q44 q45) :); have q59 := (fun (q8 : ¬Tropic.Promo q4 true q9 (zHt Q)) => have q32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 (zHt Q) 15 rfl rfl) q8 :);
                            have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q32 _ q56 :); (Tropic.Lin.finish q4 q11 true q9 true (Tropic.Pack.spot (Nat.pow 15 1))
                            (@Tropic.spot_intro q4 _ 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q57) 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q51 :) :); have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :);
                            have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 (zHt Q) 15 rfl rfl) _ _ q21 hQ (Tropic.Step.cmp_link _ q20 _ _ q60 q26) (Tropic.Mag.rootMark q4 q5) :);
                            have q62 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 (zHt Q) 15 rfl rfl) q60 q26 (Tropic.Mag.twoMark q4 q5) :);
                            have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q7) _ (Tropic.Mag.plus _ _ _ _ q61 _ q62) q63 :); (Tropic.Mag.finish _ _ q64 :)
                          exact Classical.byContradiction q65)

lemma LoadsMat.mul {P Q : zMat S} (hP : LoadsMat P) (hQ : LoadsMat Q) :
    LoadsMat (P*Q) := by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1
                          have q2 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (ScaleSeq.Q 25000000) (ScaleSeq.Q 1000000000) (Tropic.Step.one q4)) (@Iff.refl _) (ScaleSeq.Q_gap q2)
                          let q7 := zHt (P * Q)
                          have q8 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => q7) fun h => zHt Q)) (Tropic.fork q4 3 (fun h => zHt P)
                            (Tropic.fork q4 4 (fun h => zHt P + zHt Q) fun h => Tropic.Op.sub q4 q7 (zHt P + zHt Q))) }) 3 (zHt P) 11 rfl rfl
                          have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => q7) fun h => zHt Q)) (Tropic.fork q4 3 (fun h => zHt P)
                            (Tropic.fork q4 4 (fun h => zHt P + zHt Q) fun h => Tropic.Op.sub q4 q7 (zHt P + zHt Q))) }) 2 (zHt Q) 11 rfl rfl
                          have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => q7) fun h => zHt Q)) (Tropic.fork q4 3 (fun h => zHt P)
                            (Tropic.fork q4 4 (fun h => zHt P + zHt Q) fun h => Tropic.Op.sub q4 q7 (zHt P + zHt Q))) }) 4 (zHt P + zHt Q) 11 rfl rfl
                          have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (@Eq.refl (Obj.El (fixed ℝ)) (zHt P + zHt Q))
                          have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q4 _ 1 q7 11 rfl rfl) (Tropic.Op.subRow q4 q7 (zHt P + zHt Q))
                          have q13 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                          have q16 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => q7) fun h => zHt Q)) (Tropic.fork q4 3 (fun h => zHt P)
                            (Tropic.fork q4 4 (fun h => zHt P + zHt Q) fun h => Tropic.Op.sub q4 q7 (zHt P + zHt Q))) }) 0 (ScaleSeq.Q 1000000000) 11 rfl rfl
                          have q17 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => q7) fun h => zHt Q)) (Tropic.fork q4 3 (fun h => zHt P)
                            (Tropic.fork q4 4 (fun h => zHt P + zHt Q) fun h => Tropic.Op.sub q4 q7 (zHt P + zHt Q))) }) 1 q7 11 rfl rfl
                          have q18 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => q7) fun h => zHt Q)) (Tropic.fork q4 3 (fun h => zHt P)
                            (Tropic.fork q4 4 (fun h => zHt P + zHt Q) fun h => Tropic.Op.sub q4 q7 (zHt P + zHt Q))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                          have q22 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => q7) fun h => zHt Q)) (Tropic.fork q4 3 (fun h => zHt P)
                            (Tropic.fork q4 4 (fun h => zHt P + zHt Q) fun h => Tropic.Op.sub q4 q7 (zHt P + zHt Q))) }) 5 (Tropic.Op.sub q4 q7 (zHt P + zHt Q)) 11 rfl rfl
                          have q23 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (zHt P + zHt Q))) (Tropic.Op.leSub q4 q7 (zHt P + zHt Q)) (@zHt_mul S qi1 P Q)
                          have q36 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => q7) fun h => zHt Q)) (Tropic.fork q4 3 (fun h => zHt P)
                            (Tropic.fork q4 4 (fun h => zHt P + zHt Q) fun h => Tropic.Op.sub q4 q7 (zHt P + zHt Q))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                          have q38 := fun (q1 : ¬LoadsMat (P * Q)) => have q20 := (fun (q14 : Tropic.Promo q4 true q7 (zHt P)) => have q15 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q8 _ _
                            (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) hP (@Tropic.Step.cmp_link q4 _ q7 _ (@Tropic.Step.promo_cmp q4 q7 _ _ q14) (@Tropic.Step.cmp_z q4 _ q7 _ q1)) (@Tropic.Mag.rootMark q4 _)) _
                            (@Tropic.Mag.weak q4 _ _ _ q7 _ (@Tropic.spot_intro q4 _ 1 q7 11 rfl rfl) _ _ q8 (@Tropic.Step.promo_cmp q4 q7 _ _ q14) (@Tropic.Step.cmp_z q4 _ q7 _ q1) (@Tropic.Mag.twoMark q4 _)) :);
                            have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q17 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q15 q18 :); (Tropic.Mag.finish _ _ q19 :) :); have q21 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q8 q20) :); have q28 := (fun (q25 : Tropic.Good q4 true true q7) => have q26 := (Tropic.Step.sign_zero q4 q7 (@zHt_nonneg S (P * Q)) q25 :);
                            (Tropic.Step.cmp_z q4 (ScaleSeq.Q 25000000) q7 (ScaleSeq.Q 1000000000) q1 q26 :) :); have q30 := (fun (q6 : ¬Tropic.Promo q4 true q7 (zHt Q)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q9 q6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q22 q23) :); (Tropic.Lin.finish q4
                            ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => q7) fun h => zHt Q)) (Tropic.fork q4 3 (fun h => zHt P) (Tropic.fork q4 4 (fun h =>
                            zHt P + zHt Q) fun h => Tropic.Op.sub q4 q7 (zHt P + zHt Q))) }) true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) q28 :) :);
                            have q31 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30) :); have q32 := (Tropic.Step.cmp_z q4 (ScaleSeq.Q 25000000) q7 (ScaleSeq.Q 1000000000) q1 :); have q33 := (Tropic.Step.cmp_link _
                            (Tropic.Step.two q4) _ _ q31 q32 :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q16 hQ q33 (Tropic.Mag.rootMark q4 (ScaleSeq.Q 25000000)) :); have q35 := (Tropic.Mag.plus _ _ _ _ q34 _
                            (@Tropic.Mag.weak q4 _ _ _ q7 _ q17 _ _ q9 q31 q32 (@Tropic.Mag.twoMark q4 _)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q17 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q35 q36 :);
                            (Tropic.Mag.finish _ _ q37 :)
                          exact Classical.byContradiction q38)


lemma Vol.shift (hm : Vol m) (x : HP S (HFin m))
    {z : S ⟶ᵢ fixed ℤ} (hz : LoadsRaw z) : LoadsMat (hpShift x z) := by
  have he : hexp (hlog (Igneous.expU 6000)) = Igneous.expU 6000 := by
    have h : 0 < Igneous.expU 6000 := by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := fun (q1 : ¬0 < Igneous.expU 6000) => q1 (@And.left _ _ (@Igneous.expU_large _))
                                          exact Classical.byContradiction q2)
    (suffices q0 : ∀ (capture : ℝ), 0 < capture → Real.exp (Real.log capture) = capture from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := Igneous.expU 6000
        let q10 := hlog q4
        have q21 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q19 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q18 := (fun
          (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
          have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q4) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q10 _ (fun i => Real.log (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) q12 :);
          have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q10) _ q13 :); have q15 := (Transfer.tr_eq _ _ (hexp q10) _ _ _ q14 (Rep.reidx q3 q8) :); have q17 := (Transfer.finish _ _ q15 (fun (q16 : ShelfModel.Sample) => q0 _
          (q9 q16)) :); (Transfer.doneBase q8.stage _ q17 :) :); (Transfer.dischargeProof _ _ _ h _ q7 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q19 :)
        exact Transfer.doneClose _ _ q21); clear h; intro capture h); exact Real.exp_log h
  rw [Igneous.log_expU] at he
  have hb := zHt_hpShift x z (u := Igneous.U ^ (6001:ℕ)) (by (set_option backward.isDefEq.respectTransparency false in
                                                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                              have q5 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (ScaleSeq.Q 0)
                                                              have q7 := fun (q2 : (¬Tropic.Good q4 true false (Igneous.U ^ 6001) :)) => @Iff.mp (0 < ScaleSeq.Q 0) (¬Tropic.Good q4 true true (ScaleSeq.Q 0)) q5 (@And.left _ _
                                                                (@ScaleSeq.Q_large _)) (@Iff.mp _ _ (@Tropic.Step.pow_odd q4 _ _ 3000 rfl _) (@Tropic.Step.sign_cover q4 _ q2))
                                                              have q8 := fun (q1 : (¬0 ≤ Igneous.U ^ 6001 :)) => q1 (Classical.byContradiction q7)
                                                              exact Classical.byContradiction q8)) (fun s => by
    rw [he]
    have h1 : (1:ℝˢ) ≤ m := by
      have t : Nonempty (HFin m) := ⟨x s⟩
      (suffices q0 : ∀ {x11 : ℕ}, (Nonempty (Fin x11)) → @LE.le ℝ _ 1 (Nat.cast x11) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q15 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Nonempty (Fin (q2 (q6.run i)))) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
            (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage ℝ 1) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q6.run i))
            (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
            (hnatCast m) _ (fun i => Nat.cast (q2 (q6.run i))) q8 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 (q7 q13)) :);
            (Transfer.doneBase q6.stage _ q14 :) :); (Transfer.dischargeProof _ _ _ t _ (Transfer.tr_nonempty (HFin m) _ q5) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
          exact Transfer.doneClose _ _ q19); clear m shift hm x t; intro m t)
      exact_mod_cast (Classical.choice t).pos
    exact le_trans (show _ ≤ Igneous.expU 6000 by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 : (Hy ℝ) := hintCast (ieval z s)
                                                   let q3 := |q2|
                                                   let q4 := Igneous.expU 6000
                                                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                   have q9 := fun (q5 : Tropic.Good q7 false false (Tropic.Step.one q7)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                                   let q11 := Tropic.Op.neg q7 q2
                                                   let q12 := Igneous.expU 5119
                                                   let q13 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q11) (Tropic.fork q7 1 (fun h => q2) fun h => Tropic.Step.zero q7))
                                                                                      (Tropic.fork q7 3 (fun h => Tropic.Op.sub q7 q3 q11) (Tropic.fork q7 4 (fun h => q3) fun h => Tropic.Op.sub q7 q3 q4))) (Tropic.fork q7 8
                                                     (Tropic.fork q7 6 (fun h => q4) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q3 q2) fun h => Tropic.Step.one q7)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q12) fun h =>
                                                     Tropic.Step.cost q7 q12) (Tropic.fork q7 11 (fun h => ScaleSeq.Q 1000000000000) fun h => Tropic.Step.cost q7 (ScaleSeq.Q 1000000000000)))) }
                                                   have q14 := Tropic.spot_intro q7 q13 3 (Tropic.Op.sub q7 q3 q11) 15 rfl rfl
                                                   have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q7 q13 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q3 15 rfl rfl) (Tropic.Op.subRow q7 q3 q11)
                                                   have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 5 _ 15 rfl rfl) q4 _ (@Tropic.spot_intro q7 q13 6 q4 15 rfl rfl) q3 _
                                                     (Tropic.spot_intro q7 q13 4 q3 15 rfl rfl) (@Tropic.Op.subRow q7 q3 q4))
                                                   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 0 _ 15 rfl rfl) q2 _ (@Tropic.spot_intro q7 _ 1 q2 15 rfl rfl) _ _
                                                     (@Tropic.spot_intro q7 _ 2 _ 15 rfl rfl) (@Tropic.Op.negRow q7 q2))) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                                                   have q18 := Tropic.spot_intro q7 q13 2 (Tropic.Step.zero q7) 15 rfl rfl
                                                   have q19 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                                   have q20 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q18 (Tropic.Step.of_zero _ _ true q19)
                                                   have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q20
                                                   let q24 := Tropic.Step.two q7
                                                   have q25 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 7 _ 15 rfl rfl) q2 _
                                                     (Tropic.spot_intro q7 q13 1 q2 15 rfl rfl) q3 _ (Tropic.spot_intro q7 q13 4 q3 15 rfl rfl) (@Tropic.Op.subRow q7 q3 q2)) _ q16)
                                                   have q27 := Tropic.spot_intro q7 q13 8 (Tropic.Step.one q7) 15 rfl rfl
                                                   have q28 := Igneous.expU_gap _ _ (@Nat.le_of_ble_eq_true (Nat.succ 5119) 6000 rfl)
                                                   have q29 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q4 (Tropic.Step.one q7)) (@Iff.refl _) q28
                                                   have q31 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q12 (ScaleSeq.Q 25000000)) (ScaleSeq.Q 1000000000000))
                                                   have q32 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
                                                   have q37 := fun (q35 : Tropic.Good q7 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (@And.left _ _
                                                     (@Igneous.expU_large _)) (Tropic.Step.of_zero q7 q12 true q35)
                                                   have q38 := Tropic.spot_intro q7 q13 10 (Tropic.Step.cost q7 q12) 15 rfl rfl
                                                   have q39 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q12 (ScaleSeq.Q 25000000)) (ScaleSeq.Q 1000000000000))
                                                   have q40 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q7 q13 9 q12 15 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q7 q12) q37 q39
                                                   have q43 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))))) 15 rfl rfl
                                                   have q45 := Tropic.spot_intro q7 q13 11 (ScaleSeq.Q 1000000000000) 15 rfl rfl
                                                   have q46 := Tropic.Step.cost_lb q7 (ScaleSeq.Q 1000000000000)
                                                   have q47 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000000 rfl
                                                   have q48 := @Iff.mp _ (¬Tropic.Cmp q7 (ScaleSeq.Q 25000000) (ScaleSeq.Q 1000000000000) (Tropic.Step.one q7)) (@Iff.refl _) (ScaleSeq.Q_gap q47)
                                                   have q49 := Tropic.Mag.weak _ _ _ q24 _ _ q45 _ _ (@Tropic.spot_intro q7 q13 12 _ 15 rfl rfl) q46 (Tropic.Step.cmp_z _ _ _ _ q48) q39
                                                   have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q13 _ _ _ (@Tropic.spot_intro q7 q13 12 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q31)) _ q49
                                                   have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q13 _ _ (@Tropic.Mag.ofOne q7 q13 _ q27)) _ q50
                                                   have q52 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 15 11))))))) 15 rfl rfl
                                                   have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q45 q48 q9 _ q51 q52
                                                   have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q13 _ _ (@Tropic.Mag.ofOne q7 q13 _ q27)) _ (@Tropic.Mag.plus q7 q13 _ _ (@Tropic.Mag.marked q7 q13 _ q12 _ q38
                                                     (@Tropic.Mag.leftMark q7 _ q12 _ (Tropic.Mag.leftMark _ _ _ _ q31))) _ q40)
                                                   have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q7 q13 9 q12 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Igneous.expU_large _))) q9 _ q54
                                                     (@Tropic.checked q7 q13 _ 15 rfl rfl)
                                                   have q57 := fun (q26 : Tropic.Promo q7 true q4 q2) => have q30 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q26) (Tropic.Step.cmp_z _ _ _ _ q29) :);
                                                     have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q7 q13 9 q12 15 rfl rfl) (hz s) q30 q32 :); have q34 := (Tropic.Mag.plus _ _ _ _
                                                     (@Tropic.Mag.ofUnit q7 q13 _ _ (@Tropic.Mag.ofOne q7 q13 _ q27)) _ q33 :); have q41 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.weak q7 q13 _ q24 q4 _
                                                     (Tropic.spot_intro q7 q13 6 q4 15 rfl rfl) q2 _ (Tropic.spot_intro q7 q13 1 q2 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q26) (Tropic.Step.cmp_z _ _ _ _ q29) q39) :);
                                                     have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q13 _ q12 _ (@Tropic.spot_intro q7 q13 10 _ 15 rfl rfl) (@Tropic.Mag.leftMark q7 _ q12 _
                                                     (Tropic.Mag.leftMark _ _ _ _ q31))) _ q41 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q7 q13 6 q4 15 rfl rfl) q29 q9 _
                                                     (Tropic.Mag.plus _ _ _ _ q34 _ q42) q43 :); have q56 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q53) q55 :); (Tropic.Mag.finish _ _ q56 :)
                                                   have q58 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q2 15 rfl rfl) q57
                                                   have q59 := Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q58
                                                   have q81 := fun (q1 : ¬q3 ≤ q4) => have q62 := (fun (q60 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q3 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q3 q4)
                                                     (@Tropic.Step.sign_cover q7 _ q60)) :); have q63 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q7 q13 5 _ 15 rfl rfl) (Classical.byContradiction q62) :); have q67 := (fun
                                                     (q23 : ¬Tropic.Cmp q7 q24 q4 (Tropic.Op.sub q7 q3 q2)) => have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q13 7 _ 15 rfl rfl) q23 :);
                                                     have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q64 (Tropic.Pack.spot (Nat.pow 15 5)) q63 :); (Tropic.Lin.finish q7 q13 true q4 true
                                                     (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q7 q13 6 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q65) 0 (@Tropic.checked q7 q13 _ 15 rfl rfl) (@Iff.mp _ _
                                                     (@Tropic.Op.ltNot q7 _ q4) (@And.left _ _ (@Igneous.expU_large _))) :) :); have q68 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) (Tropic.Step.cmp_z _ _ _ _ q29) :);
                                                     have q69 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q3 q11) true (Tropic.Op.maxComp q7 q2 q11 q68) :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 q69) (Tropic.Pack.spot (Nat.pow 15 5)) q63 :); have q73 := (fun (q10 : ¬Tropic.Promo q7 false q4 q2) =>
                                                     have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q2 15 rfl rfl) q10 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q22 _ q70 :);
                                                     (Tropic.Lin.finish q7 q13 true q4 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro q7 _ 6 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot
                                                     (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q71) 0 (@Tropic.checked q7 q13 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q4) (@And.left _ _ (@Igneous.expU_large _))) :) :);
                                                     have q74 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73) :); have q75 := (Tropic.Step.cmp_link _ q24 _ _ q74 (Tropic.Step.cmp_z _ _ _ _ q29) :);
                                                     have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q7 q13 9 q12 15 rfl rfl) (hz s) q75 q32 :); have q77 := (Tropic.Mag.plus _ _ _ _
                                                     (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 8 _ 15 rfl rfl))) _ q76 :); have q78 := (Tropic.Mag.plus _ _ _ _ q77 _ (@Tropic.Mag.plus q7 q13 _ _
                                                     (@Tropic.Mag.marked q7 q13 _ q12 _ q38 (@Tropic.Mag.leftMark q7 _ q12 _ (Tropic.Mag.leftMark _ _ _ _ q31))) _ (@Tropic.Mag.plus q7 q13 _ _ q40 _ (@Tropic.Mag.weak q7 q13 _ q24 q4 _
                                                     (Tropic.spot_intro q7 q13 6 q4 15 rfl rfl) q2 _ (Tropic.spot_intro q7 q13 1 q2 15 rfl rfl) q74 (Tropic.Step.cmp_z _ _ _ _ q29) q39))) :);
                                                     have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q7 q13 6 q4 15 rfl rfl) q29 q9 _ q78 q43 :); have q80 := (Tropic.Mag.joinOut _ _ _ _
                                                     (Tropic.Mag.joinOut _ _ _ _ q79 q53) q55 :); (Tropic.Mag.finish _ _ q80 :)
                                                   exact Classical.byContradiction q81))
      (le_mul_of_one_le_left (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := Igneous.expU 6000
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Igneous.expU_large _))
                                    (Tropic.Step.sign_cover _ _ q3)
                                  have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                                  exact Classical.byContradiction q8)) h1))
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.le_of_ble_eq_true (Nat.succ 25000000) 1000000000 rfl
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := ScaleSeq.Q 25000000
   let q6 := Tropic.Step.one q4
   have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (ScaleSeq.Q 1000000000) q6) (@Iff.refl _) (ScaleSeq.Q_gap q2)
   let q10 := zHt (hpShift x z)
   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
   let q12 := Igneous.U ^ 6001
   let q13 := 6 + q12
   let q14 := ScaleSeq.Q 0
   let q15 : (Tropic.Basis q4) := { base := 24017, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => ScaleSeq.Q 1000000000) (Tropic.fork q4 1 (fun h => q10) fun h => hnatCast m)) (Tropic.fork q4 3 (fun h => q14)
                                      (Tropic.fork q4 4 (fun h => q12) fun h => q13))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => hnatCast m * q13) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q14) fun h => q6)) (Tropic.fork q4 10
     (Tropic.fork q4 9 (fun h => q5) fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 q10 (hnatCast m * q13)) fun h => 6))) }
   have q16 := Tropic.spot_intro q4 q15 6 (hnatCast m * q13) 24017 rfl rfl
   have q17 := Tropic.spot_intro q4 q15 11 (Tropic.Op.sub q4 q10 (hnatCast m * q13)) 24017 rfl rfl
   have q18 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q10 (hnatCast m * q13))) (@Tropic.Op.leSub q4 q10 _) hb
   let q29 := Tropic.Step.two q4
   have q32 := Tropic.spot_intro q4 q15 2 (hnatCast m) 24017 rfl rfl
   have q33 := Tropic.spot_intro q4 q15 0 (ScaleSeq.Q 1000000000) 24017 rfl rfl
   have q34 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q5 q14)
   have q40 := fun (q36 : Tropic.Good q4 false false q14) => have q37 := (Tropic.Step.of_zero q4 q12 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 q14 q12 6000 rfl) q36) :); have q38 := (Iff.mp
     (Tropic.Step.pow_odd q4 q14 q12 3000 rfl true) q37 :); (@Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q14) (@And.left _ _ (@ScaleSeq.Q_large _)) q38 :)
   have q41 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q15 3 q14 24017 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q12 24017 rfl rfl) _ rfl q40
   have q42 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 q5 q14) _ q41
   have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q15 _ _ (@Tropic.Mag.marked q4 q15 _ q14 _ (@Tropic.spot_intro q4 q15 7 _ 24017 rfl rfl) (@Tropic.Mag.rightMark q4 _ q5 q14 q34)) 6001) _ (@Tropic.Mag.times q4 q15 _ _
     (@Tropic.Mag.weak q4 q15 _ q29 q14 _ (Tropic.spot_intro q4 q15 3 q14 24017 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 7 _ 24017 rfl rfl) (@Tropic.Step.cost_lb q4 q14) q40 (@Tropic.Mag.twoMark q4 _)) 6001)
   have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 12 6 24017 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q12 24017 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q13 24017 rfl rfl) rfl
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _ (@Tropic.spot_intro q4 q15 12 _ 24017 rfl rfl) q6 _ (@Tropic.spot_intro q4 q15 8 q6 24017 rfl rfl) 1 6 (@Tropic.Op.castRow q4 6))) _ q46
   have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 8 q6 24017 rfl rfl)
   have q50 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q49)
   have q72 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 q14)
   have q76 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 24017 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 24017 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 24017 3)) 6001) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 4))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 24017 2)) (Tropic.Pack.spot (Nat.pow 24017 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 7))) 6001) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 24017 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 3)))) 6001)) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 24017 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 24017 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 5)))))))) 24017 rfl rfl
   have q80 := fun (q78 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q78)
   have q81 := ScaleSeq.Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 25000000 rfl)
   have q82 := @Iff.mp _ (¬Tropic.Cmp q4 q14 q5 q6) (@Iff.refl _) q81
   have q83 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q4 q15 9 q5 24017 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 10 _ 24017 rfl rfl) (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q82) q72
   have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q15 _ q5 _ (@Tropic.spot_intro q4 q15 10 _ 24017 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q34)) _ q83
   have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q15 _ _ q49) _ q84
   have q86 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 24017 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 24017 8)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 24017 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 9))))))) 24017 rfl rfl
   have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 8 q6 24017 rfl rfl) _ _ (Tropic.spot_intro q4 q15 9 q5 24017 rfl rfl) q82 q80 _ q85 q86
   have q89 := fun (q1 : ¬LoadsMat (hpShift x z)) => have q24 := (fun (q21 : Tropic.Good q4 true true q10) => have q22 := (Tropic.Step.sign_zero q4 q10 (@zHt_nonneg S (hpShift x z)) q21 :); (Tropic.Step.cmp_z q4 q5 q10
     (ScaleSeq.Q 1000000000) q1 q22 :) :); have q26 := (fun (q9 : ¬Tropic.Promo q4 true q10 (hnatCast m * q13)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 6)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 11))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q17 q18) :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q10 _
     (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 11 _ 24017 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 24017 rfl rfl) q10 _ (@Tropic.spot_intro q4 _ 1 q10 24017 rfl rfl) (@Tropic.Op.subRow q4 q10 _))) _ q19 :);
     (Tropic.Lin.finish q4 q15 true q10 true (Tropic.Pack.spot (Nat.pow 24017 1)) (@Tropic.spot_intro q4 _ 1 q10 24017 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 24017 11)) (Tropic.Pack.spot
     (Nat.pow 24017 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 11))))) q20 0
     (@Tropic.checked q4 q15 _ 24017 rfl rfl) q24 :) :); have q27 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26) :); have q28 := (Tropic.Step.cmp_z q4 q5 q10 (ScaleSeq.Q 1000000000) q1 :); have q31 := (fun
     (q8 : Tropic.Good q4 false false (hnatCast m)) => Tropic.Step.cmp_link _ q29 _ _ q27 q28 (@Tropic.Step.prod_left q4 _ q13 _ rfl q8) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ q33 hm q31 (Tropic.Mag.leftMark _ _ _ _ q34) :);
     have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.ofUnit q4 q15 _ _ (@Tropic.Mag.ofMul q4 q15 _ _ q32 q13 _ (@Tropic.spot_intro q4 q15 5 q13 24017 rfl rfl) _ _ q16 rfl (@Tropic.Step.cmp_link q4 q29 q10 _ q27 q28))) :);
     have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ q33 hm q31 (Tropic.Mag.rootMark q4 q5) :); have q54 := (fun (q52 : Tropic.Good q4 false false q13) => Tropic.Step.cmp_link _ q29 _ _ q27 q28
     (@Tropic.Step.prod_right q4 _ q13 _ rfl q52) :); have q60 := (fun (q48 : Tropic.Cmp q4 q29 q13 q6) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 q13 24017 rfl rfl) _ _
     (Tropic.spot_intro q4 q15 8 q6 24017 rfl rfl) q48 q54 (Tropic.Mag.twoMark q4 q5) :); have q56 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q15 q5 q29 q10 _ (Tropic.spot_intro q4 q15 1 q10 24017 rfl rfl) _ _ q16 q27 q28
     (@Tropic.Mag.twoMark q4 q5)) _ q55 :); have q57 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q15 q5 _ (@Tropic.Mag.ofMul q4 q15 _ _ q32 q13 _ (Tropic.spot_intro q4 q15 5 q13 24017 rfl rfl) _ _ q16 rfl
     (@Tropic.Step.cmp_link q4 q29 q10 _ q27 q28))) _ q56 :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q51) _ q57 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _
     (Tropic.spot_intro q4 q15 1 q10 24017 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q7) _ q58 (@Tropic.checked q4 q15 _ 24017 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q4 q15 8 q6 24017 rfl rfl) q60 :); have q62 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 8))) q61 6 :); have q69 := (fun (q66 : Tropic.Good q4 true true q13) =>
     have q67 := (Tropic.Step.prod_sign q4 (hnatCast m) q13 (hnatCast m * q13) rfl false true (trop_hnatCast m) q66 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q26) q67 :) :); have q71 := (fun
     (q45 : ¬Tropic.Cmp q4 q29 q13 q12) => have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 4 q12 24017 rfl rfl) q45 :); have q64 := (Tropic.Lin.plus _ _ _ _ _ q62 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 24017 4))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q47) _ q64 :); (Tropic.Lin.finish q4 q15 true q13 true (Tropic.Pack.spot (Nat.pow 24017 5))
     (Tropic.spot_intro q4 q15 5 q13 24017 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 24017 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 24017 8)) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 24017 12)) (Tropic.Pack.spot (Nat.pow 24017 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 5))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 8))) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 24017 4))))) q65 0 (@Tropic.checked q4 q15 _ 24017 rfl rfl) q69 :) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q15 5 q13 24017 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q12 24017 rfl rfl) (Classical.byContradiction q71) q54 q72 :); have q74 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q15 _ q29 q10 _
     (@Tropic.spot_intro q4 q15 1 q10 24017 rfl rfl) _ _ q16 q27 q28 (@Tropic.Mag.twoMark q4 _)) _ q73 :); have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q43) _ (Tropic.Mag.plus _ _ _ _ q44 _ q74) :);
     have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q4 q15 1 q10 24017 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q7) _ q75 q76 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q77 q87) :)
   exact Classical.byContradiction q89)

end OAI.NumberTheory.RankCircuits.Pas
