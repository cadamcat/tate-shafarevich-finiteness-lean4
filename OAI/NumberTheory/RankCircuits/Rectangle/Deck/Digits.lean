-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Box
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Basin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params) {p : HPrime} {x y : ℝˢ} {j k : ℕˢ}

/-- j digits give the width x. -/
structure Digits (p) (j : ℕˢ) (x) : Prop where
  hp : z.Has p
  strip : z.Strip x
  approx : z.fare p j =ₐ[z.G.v] x

lemma step_digits (hp : z.Has p) (hx : z.Strip x) : z.Digits p (z.step p x) x :=
  ⟨hp,hx,z.step_approx hp hx.1⟩

lemma fare_nat_le : z.fare p j ≤ z.fare p k ↔ j ≤ k := by
  rw [z.fare_mono]; (suffices q0 : ∀ {j k : ℕ}, LE.le (α := ℤ) (Nat.cast j) (Nat.cast k) ↔ j ≤ k from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt j) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast j) _
                          (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q18 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4
                          (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt k) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                          (hnatCast k) _ (fun i => Nat.cast (q4 i)) q8 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q6 q5 :);
                          have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => @q0 (q2 q15) (q4 q15) :); have q17 := (Transfer.finish _ _
                          (Transfer.tr_iff _ _ _ _ q12 q14) q16 :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
                        exact Transfer.doneClose _ _ q22); clear j k fare_nat_le; intro j k); exact_mod_cast Iff.rfl

variable {z}
namespace Digits
variable (h : z.Digits p j x)

include h
lemma bound : j ≤ z.countMaster p := by
  rw [← z.fare_nat_le (p := p)]
  apply le_trans _ (z.fare_step ..).1
  have v := h.strip
  -- Need gap 1.
  have small : z.fare p j ≤ x + 1 := by (set_option backward.isDefEq.respectTransparency false in
                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                         let q5 := Tropic.Step.one q4
                                         have q6 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => fare z p (hnatCast j) - x) (Tropic.fork q4 1 (fun h => q5) fun h => x)) (Tropic.fork q4 3 (fun h =>
                                           x + 1) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hintCast (hnatCast j) * HPrime.log p / hnatCast z.n) (x + 1)) fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast z.n)) }) 4
                                           (Tropic.Op.sub q4 (hintCast (hnatCast j) * HPrime.log p / hnatCast z.n) (x + 1)) 13 rfl rfl
                                         have q7 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => fare z p (hnatCast j) - x) (Tropic.fork q4 1 (fun h => q5) fun h => x)) (Tropic.fork q4 3 (fun h =>
                                           x + 1) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hintCast (hnatCast j) * HPrime.log p / hnatCast z.n) (x + 1)) fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast z.n)) }) 3
                                           (x + 1) 13 rfl rfl
                                         have q8 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => fare z p (hnatCast j) - x) (Tropic.fork q4 1 (fun h => q5) fun h => x)) (Tropic.fork q4 3 (fun h =>
                                           x + 1) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hintCast (hnatCast j) * HPrime.log p / hnatCast z.n) (x + 1)) fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast z.n)) }) 5 (hintCast
                                           (hnatCast j) * HPrime.log p / hnatCast z.n) 13 rfl rfl
                                         have q9 := Tropic.Op.subRow q4 (hintCast (hnatCast j) * HPrime.log p / hnatCast z.n) (x + 1)
                                         have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q9)
                                         have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 x 13 rfl rfl) _ _ q8 (@Tropic.Op.subRow q4 _ x)
                                         have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ x _ (@Tropic.spot_intro q4 _ 2 x 13 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 1 q5 13 rfl rfl) _ _
                                           (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                         have q17 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => fare z p (hnatCast j) - x) (Tropic.fork q4 1 (fun h => q5) fun h => x)) (Tropic.fork q4 3 (fun h =>
                                           x + 1) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hintCast (hnatCast j) * HPrime.log p / hnatCast z.n) (x + 1)) fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast z.n)) }) 0 (fare z p
                                           (hnatCast j) - x) 13 rfl rfl
                                         have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) z.bar q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
                                         have q24 := Tropic.Step.cmp_link q4 (Scale.v z.r) z.bar q5 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q23)
                                         have q26 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => fare z p (hnatCast j) - x) (Tropic.fork q4 1 (fun h => q5) fun h => x)) (Tropic.fork q4 3 (fun h =>
                                           x + 1) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hintCast (hnatCast j) * HPrime.log p / hnatCast z.n) (x + 1)) fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast z.n)) }) 1 q5 13 rfl rfl
                                         have q27 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q5 (fare z p (hnatCast j) - x)) (@Iff.refl _) (approx h)
                                         have q29 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => fare z p (hnatCast j) - x) (Tropic.fork q4 1 (fun h => q5) fun h => x)) (Tropic.fork q4 3 (fun h =>
                                           x + 1) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hintCast (hnatCast j) * HPrime.log p / hnatCast z.n) (x + 1)) fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast z.n)) })
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
                                         have q31 := fun (q1 : ¬fare z p (hnatCast j) ≤ x + 1) => have q15 := (fun (q13 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (hintCast (hnatCast j) * HPrime.log p / hnatCast z.n) (x + 1))) => q1
                                           (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q13)) :); have q16 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q6 (Classical.byContradiction q15) :); have q21 := (fun
                                           (q2 : ¬Tropic.Promo q4 true q5 (fare z p (hnatCast j) - x)) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 4)) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))
                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q2) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q12) _ q18 :); (Tropic.Lin.finish q4
                                           ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => fare z p (hnatCast j) - x) (Tropic.fork q4 1 (fun h => q5) fun h => x)) (Tropic.fork q4 3 (fun h => x + 1) (Tropic.fork q4 4
                                           (fun h => Tropic.Op.sub q4 (hintCast (hnatCast j) * HPrime.log p / hnatCast z.n) (x + 1)) fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast z.n)) }) true q5 true (Tropic.Pack.spot
                                           (Nat.pow 13 1)) (@Tropic.spot_intro q4 _ 1 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                           (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                           (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q19 0
                                           (@Tropic.checked q4 _ _ 13 rfl rfl) (Tropic.Step.pos_one q4) :) :); have q22 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q21) :); have q25 := (Tropic.Step.cmp_link _
                                           (Tropic.Step.two q4) _ _ q22 q24 :); have q28 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q26 _ _ q17 q22 q24 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :);
                                           have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q26 q27 q25 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
                                         exact Classical.byContradiction q31)
  exact small.trans (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                         let q4 := Tropic.Step.two q3
                         let q5 := Tropic.Step.one q3
                         have q6 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Scale.v z.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                         have q7 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                         let q8 := Scale.v z.u
                         have q9 := @Iff.mp _ (¬Tropic.Cmp q3 q8 z.bar q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
                         let q10 := z.bar ^ 2
                         have q11 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => z.bar) fun h => q10)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => x) fun h =>
                           x + 1) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (x + 1) q10) fun h => Tropic.Op.sub q3 x z.bar)) }) 1 z.bar 15 rfl rfl
                         have q12 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => z.bar) fun h => q10)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => x) fun h =>
                           x + 1) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (x + 1) q10) fun h => Tropic.Op.sub q3 x z.bar)) }) 2 q10 15 rfl rfl
                         have q13 := Tropic.Mag.ofPow _ _ _ _ q11 _ _ q12 _ (@Eq.refl (Obj.El (fixed ℝ)) q10) (Tropic.Step.cmp_z _ _ _ _ q9)
                         have q14 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q13)
                         have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) q10 _ q12 _ _ (@Tropic.spot_intro q3 _ 4 _ 15 rfl rfl)
                           (@Tropic.Op.subRow q3 _ q10))) _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 6 _ 15 rfl rfl) _ _ q11 x _ (@Tropic.spot_intro q3 _ 3 x 15 rfl rfl) (@Tropic.Op.subRow q3 x _))
                         have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ x _ (@Tropic.spot_intro q3 _ 3 x 15 rfl rfl) q5 _ (@Tropic.spot_intro q3 _ 0 q5 15 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 15 rfl rfl) rfl) _ q16
                         have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ q8 _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q5 15 rfl rfl))) _ q14
                         have q22 := fun (q20 : Tropic.Good q3 false false q10) => Tropic.Step.cmp_z _ _ _ _ q9 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q3 _ q10 1 (@Eq.refl (Obj.El (fixed ℝ)) q10)) q20)
                         have q26 := fun (q18 : Tropic.Cmp q3 q4 q10 q5) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q3 _ 0 q5 15 rfl rfl) q18 q22 (Tropic.Mag.twoMark q3 q8) :);
                           have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q3 _ q8 q8 q5 _ (@Tropic.spot_intro q3 _ 0 q5 15 rfl rfl) _ _ q11 q9 q7) _ q23 :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (@Tropic.spot_intro q3 _ 0 q5 15 rfl rfl) _ _ q11 q9 q7 _ (Tropic.Mag.plus _ _ _ _ q19 _ q24) (@Tropic.checked q3 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :)
                         have q27 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => z.bar) fun h => q10)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => x) fun h =>
                           x + 1) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (x + 1) q10) fun h => Tropic.Op.sub q3 x z.bar)) }) 0 q5 15 rfl rfl
                         have q28 := Tropic.Lin.plus q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => z.bar) fun h => q10)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => x) fun h =>
                           x + 1) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (x + 1) q10) fun h => Tropic.Op.sub q3 x z.bar)) }) true q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                           (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
                           (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 15 3)))))) (Tropic.Lin.ofZero _ _ true q10 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q27 q26)
                         have q32 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => z.bar) fun h => q10)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => x) fun h =>
                           x + 1) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (x + 1) q10) fun h => Tropic.Op.sub q3 x z.bar)) }) 5 (Tropic.Op.sub q3 (x + 1) q10) 15 rfl rfl
                         have q34 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => z.bar) fun h => q10)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => x) fun h =>
                           x + 1) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (x + 1) q10) fun h => Tropic.Op.sub q3 x z.bar)) }) 6 (Tropic.Op.sub q3 x z.bar) 15 rfl rfl
                         have q35 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 x z.bar)) (Tropic.Op.leSub q3 x z.bar) (And.right v)
                         have q40 := fun (q38 : Tropic.Good q3 true true q10) => Tropic.Step.cmp_z _ _ _ _ q9 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q3 _ q10 1 (@Eq.refl (Obj.El (fixed ℝ)) q10)) (@Tropic.Step.sign_zero q3 q10
                           (@Tropic.Step.pow_even q3 _ q10 1 (@Eq.refl (Obj.El (fixed ℝ)) q10)) q38))
                         have q46 := fun (q1 : ¬x + 1 ≤ wideMaster z) => have q31 := (fun (q29 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (x + 1) q10)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ q10)
                           (@Tropic.Step.sign_cover q3 _ q29)) :); have q33 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q32 (Classical.byContradiction q31) :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q33
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q34 q35) :); have q42 := (fun (q15 : ¬Tropic.Cmp q3 q4 q10 z.bar) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q15) _ q36 :); (Tropic.Lin.finish q3
                           ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => z.bar) fun h => q10)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => x) fun h => x + 1) (Tropic.fork q3 5 (fun h =>
                           Tropic.Op.sub q3 (x + 1) q10) fun h => Tropic.Op.sub q3 x z.bar)) }) true q10 true (Tropic.Pack.spot (Nat.pow 15 2)) q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q37) 0 (@Tropic.checked q3 _ _ 15 rfl rfl) q40 :) :);
                           have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q11 (Classical.byContradiction q42) q22 (Tropic.Mag.twoMark q3 q8) :); have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _
                           (@Tropic.spot_intro q3 _ 0 q5 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q14 _ q43) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _
                           (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))) q7 _ q44 (@Tropic.checked q3 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :)
                         exact Classical.byContradiction q46))

lemma runs : z.runs j =ₐ[z.G.v] x / p.log := by
  have a : z.runs j = z.fare p j / p.log := by
    have n := z.n_pos; have g := p.log_pos
    (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → ∀ {p : Nat.Primes}, 0 < Real.log (Nat.cast p.val) → ∀ {j : ℕ}, Nat.cast j / Nat.cast capture = Int.cast (Nat.cast j) * Real.log
       (Nat.cast p.val) / Nat.cast capture / Real.log (Nat.cast p.val) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q11 := fixed ℝ
        have q13 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
        let q25 : (Hy ℝ) := hnatCast z.n
        have q26 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast j) q25
        have q33 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (fare z p (hnatCast j)) (HPrime.log p)
        let q34 : (Hy ℝ) := hintCast (hnatCast j)
        have q35 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q34 * HPrime.log p) q25
        have q36 := @instMulHy._proof_1 ℝ Real.instMul q34 (HPrime.log p)
        have q37 := @hintCast._proof_1 ℝ Real.instIntCast (hnatCast j)
        have q61 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q59 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 z.n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q58 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 0) :);
          have q56 := (fun (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q7.stage p q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :);
          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q9 i).val)
          (@Transfer.Prog.models_empty q7.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (HPrime.num p) _ (fun i => Nat.cast (q9 i).val) (@Transfer.Prog.models_empty q7.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (HPrime.log p) _ (fun i =>
          Real.log (Nat.cast (q9 i).val)) q12 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); have q55 := (fun (q21 : Reidx q7.stage) (q22 : ∀ (i : ShelfModel.Sample), 0 < Real.log (Nat.cast (q9
          (q21.run i)).val)) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q2 (q7.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q7) q21) :);
          have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q30 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q9 (q21.run i)).val)
          (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (HPrime.nat._proof_1 p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q21.stage)
          (@Rep.reidx _ _ _ p q9 q10 q21))) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (HPrime.num p) _ (fun i => Nat.cast (q9 (q21.run i)).val) (@Transfer.Prog.models_empty q21.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q41) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q42 :); have q53 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q21.stage j q23) =>
          have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q23 (@Transfer.Prog.models_empty q21.stage) q24 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast j) _ q27 :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hnatCast j) _ (fun i => Nat.cast (q23 i)) (@Transfer.Prog.models_empty q21.stage) q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q25 _ (fun i =>
          Nat.cast (q2 (q7.run (q21.run i)))) q29 q31 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt j) _ q27 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast j) _
          (fun i => Nat.cast (q23 i)) (@Transfer.Prog.models_empty q21.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q34 _ (fun i => Int.cast (Nat.cast (q23 i))) (@Transfer.Prog.models_empty q21.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q9 (q21.run i)).val)) q40 q43 :); have q45 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q11 _ (q34 * HPrime.log p) _ (fun i => Int.cast (Nat.cast (q23 i)) * Real.log (Nat.cast (q9 (q21.run i)).val)) (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q44) :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q25 _ (fun i => Nat.cast (q2 (q7.run (q21.run i)))) q45 q31 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (fare z p (hnatCast j)) _ (fun i => Int.cast
          (Nat.cast (q23 i)) * Real.log (Nat.cast (q9 (q21.run i)).val) / Nat.cast (q2 (q7.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q46) :); have q48 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q11 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q9 (q21.run i)).val)) q47 q43 :); have q49 := (Transfer.tr_eq _ _ (Params.runs z j) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q32)
          (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q48) :); have q51 := (fun (q50 : ShelfModel.Sample) => @q0 _ (q8 (q21.run q50)) _ (q22 q50) (q23 q50) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q49 q51) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type ℕ) q53 :) :); (Transfer.dischargeProof _ _ _ g _ q20 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Nat.Primes) q56 :) :);
          (Transfer.dischargeProof _ _ _ n _ q6 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q59 :)
        exact Transfer.doneClose _ _ q61); clear p j h runs n g; intro capture n p g j); push_cast; field_simp
  rw [a,div_eq_mul_inv,div_eq_mul_inv]
  exact h.approx.mul_right (by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := Scale.v z.G
                                have q3 := And.right (And.right (Settings.gaps z.toSettings))
                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                let q6 := Tropic.Step.one q5
                                have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.u) z.bar q6) (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps z.toSettings)))
                                have q8 := Tropic.Step.cmp_link q5 (Scale.v z.r) z.bar q6 (And.left (And.right q3)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                have q10 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => (HPrime.log p)⁻¹) fun h => HPrime.log p)) (Tropic.fork q5 3 (fun h =>
                                  Tropic.Op.inv q5 2) (Tropic.fork q5 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) }) 0 q6 19 rfl rfl
                                have q11 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofOne _ _ _ q10)
                                have q13 := Tropic.Step.inv_good q5 (HPrime.log p) ((HPrime.log p)⁻¹) rfl false false
                                have q16 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => (HPrime.log p)⁻¹) fun h => HPrime.log p)) (Tropic.fork q5 3 (fun h =>
                                  Tropic.Op.inv q5 2) (Tropic.fork q5 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) }) 2 (HPrime.log p) 19 rfl rfl
                                have q17 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => (HPrime.log p)⁻¹) fun h => HPrime.log p)) (Tropic.fork q5 3 (fun h =>
                                  Tropic.Op.inv q5 2) (Tropic.fork q5 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) }) 1 ((HPrime.log p)⁻¹) 19 rfl rfl
                                have q21 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q6 2) (Tropic.Op.oneRow q5)
                                have q22 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => (HPrime.log p)⁻¹) fun h => HPrime.log p)) (Tropic.fork q5 3 (fun h =>
                                  Tropic.Op.inv q5 2) (Tropic.fork q5 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) }) 4 (1 / 2) 19 rfl rfl
                                have q23 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => (HPrime.log p)⁻¹) fun h => HPrime.log p)) (Tropic.fork q5 3 (fun h =>
                                  Tropic.Op.inv q5 2) (Tropic.fork q5 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) }) 3 (Tropic.Op.inv q5 2) 19 rfl rfl
                                have q24 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ q22 _ _ q23 _ _ q21) 2
                                have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzTimes q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 19 rfl rfl) _ _ q16 _ _ q22 (@Tropic.Op.subRow q5 _ _)) 2)
                                have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 19 rfl rfl) q6 _ q10 2 1 (@Tropic.Op.scaleInv q5 _ 0 1 (@Tropic.Op.castRow q5 2))) _ q25
                                have q27 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => (HPrime.log p)⁻¹) fun h => HPrime.log p)) (Tropic.fork q5 3 (fun h =>
                                  Tropic.Op.inv q5 2) (Tropic.fork q5 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) }) 5 (Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) 19 rfl rfl
                                have q28 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q5 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                have q29 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q27 q28) 2
                                have q33 := fun (q20 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 (HPrime.log p)) => have q30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))
                                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q20) 2 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q26) _ (Tropic.Lin.plus _ _ _ _ _ q30 _ q29) :);
                                  (Tropic.Lin.finish q5 ({ base := 19, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => (HPrime.log p)⁻¹) fun h => HPrime.log p)) (Tropic.fork q5 3 (fun h =>
                                     Tropic.Op.inv q5 2) (Tropic.fork q5 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) }) true q6 true (Tropic.Pack.spot (Nat.pow 19 0)) q10 (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) 2))) q31 0 (@Tropic.checked q5 _ _ 19 rfl rfl) (Tropic.Step.pos_one q5) :)
                                have q34 := Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q16 (Classical.byContradiction q33) q8 (Tropic.Mag.twoMark q5 q2)
                                have q36 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => (HPrime.log p)⁻¹) fun h => HPrime.log p)) (Tropic.fork q5 3 (fun h =>
                                  Tropic.Op.inv q5 2) (Tropic.fork q5 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                                  (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))))) 19 rfl rfl
                                have q38 := fun (q1 : ¬Grow q2 (HPrime.log p)⁻¹ 1) => have q15 := (fun (q12 : Tropic.Good q5 false false (HPrime.log p)) => Tropic.Step.cmp_z q5 q2 ((HPrime.log p)⁻¹) q6 q1 (Iff.mpr q13 q12) :);
                                  have q18 := (Tropic.Mag.ofInv _ _ _ _ q16 _ _ q17 (@Eq.refl (Obj.El (fixed ℝ)) ((HPrime.log p)⁻¹)) q15 :); have q19 := (Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q18) :);
                                  have q35 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q11 2) _ (Tropic.Mag.plus _ _ _ _ q19 _ q34) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q17 q1 q8 _ q35 q36 :);
                                  (Tropic.Mag.finish _ _ q37 :)
                                exact Classical.byContradiction q38))

lemma min (hy : z.Digits p k y) (l : x ≤ₐ[z.G.v] y) :
    z.Digits p (min j k) x := by
  rcases le_total j k with a|a
  · rwa [min_eq_left a]
  rw [min_eq_right a]
  refine ⟨h.hp,h.strip, ?_⟩
  have := (z.fare_nat_le (p := p)).mpr a
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := fare z p (hnatCast k)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Op.sub q6 (max (x - y) 0) (x - y)
   let q8 := Tropic.Step.one q6
   let q9 := q3 - x
   let q10 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q3 - y) (Tropic.fork q6 1 (fun h => q8) fun h => q9)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q7) fun h => fare z p
                                      (hnatCast j) - x) (Tropic.fork q6 5 (fun h => x) fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => y) (Tropic.fork q6 8 (fun h => hintCast
     (hnatCast k) * HPrime.log p / hnatCast q2.n) fun h => x - y)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => max (x - y) 0) fun h => Tropic.Op.sub q6 (max (x - y) 0) (Tropic.Step.zero q6)) (Tropic.fork q6 12 (fun h =>
     Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 (hintCast (hnatCast k) * HPrime.log p / hnatCast q2.n) (hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n)))) }
   have q11 := Tropic.spot_intro q6 q10 8 (hintCast (hnatCast k) * HPrime.log p / hnatCast q2.n) 25 rfl rfl
   have q12 := Tropic.Op.subRow q6 (hintCast (hnatCast k) * HPrime.log p / hnatCast q2.n) y
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 7 y 25 rfl rfl) _ _ q11 q12
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 9 (x - y) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 7 y 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 5 x 25 rfl rfl) (Tropic.Op.subRow q6 x y)
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 25 rfl rfl) x _ (@Tropic.spot_intro q6 _ 5 x 25 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ x)) _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q7 _ (@Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 9 (x - y) 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 10 _ 25 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzPlus q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 10 _ 25 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 6 _ 25 rfl rfl) _ _ q11 (@Tropic.Op.subRow q6 _ _)))
   have q18 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   have q19 := Tropic.spot_intro q6 q10 12 (Tropic.Step.zero q6) 25 rfl rfl
   have q20 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
   have q21 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q19 (Tropic.Step.of_zero _ _ true q20)
   have q22 := Tropic.spot_intro q6 q10 4 (fare z p (hnatCast j) - x) 25 rfl rfl
   let q25 := Tropic.Step.two q6
   have q26 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q7 _ (@Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 9 (x - y) 25 rfl rfl) _ _
     (@Tropic.spot_intro q6 q10 10 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q10 _ (@Tropic.Lin.radd q6 q10 q9 _ (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) x _ (Tropic.spot_intro q6 q10 5 x 25 rfl rfl) _ _ q11 (@Tropic.Op.subRow q6 _ x)) _
     (Tropic.Lin.rzNeg _ _ _ q13)) _ q26
   have q31 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q33 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q8 (And.left q31) (Tropic.Step.cmp_z _ _ _ _ q32)
   have q39 := Tropic.spot_intro q6 q10 10 (max (x - y) 0) 25 rfl rfl
   have q55 := Tropic.spot_intro q6 q10 11 (Tropic.Op.sub q6 (max (x - y) 0) (Tropic.Step.zero q6)) 25 rfl rfl
   have q58 := Tropic.spot_intro q6 q10 13 (Tropic.Op.sub q6 (hintCast (hnatCast k) * HPrime.log p / hnatCast q2.n) (hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n)) 25 rfl rfl
   have q59 := @Iff.mp (q3 ≤ fare z p (hnatCast j)) (Tropic.Good q6 true true (Tropic.Op.sub q6 (hintCast (hnatCast k) * HPrime.log p / hnatCast q2.n) (hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n))) (@Tropic.Op.leSub q6 _ _) this
   have q71 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.G) q8 (q3 - y)) (@Iff.refl _) (approx hy)
   have q72 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have q74 := fun (q1 : ¬AlmostEq (Scale.v q2.G) q3 x) => have q30 := (fun (q29 : ¬Tropic.Cmp q6 (Scale.v q2.G) q8 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q30) q33 :); have q36 := (fun (q28 : Tropic.Cmp q6 q25 q9 (q3 - y)) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) _ _
     (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@approx z p k y hy)) (Tropic.Step.cmp_link _ _ _ _ q28 q34) _ (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ _ q8 _
     (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) q9 _ (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) (Classical.byContradiction q30) q33 (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q10 _ q25 q9 _
     (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) q28 q34 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :);
     have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q27) (Tropic.Pack.spot (Nat.pow 25 0)) q37 :);
     have q42 := (fun (q40 : Tropic.Cmp q6 q25 q9 (max (x - y) 0)) => have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) (Tropic.Step.cmp_link _ _ _ _ q40 q34) _
     (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ _ q8 _ (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) q9 _ (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) (Classical.byContradiction q30) q33 (@Tropic.Mag.rootMark q6 _)) _
     (@Tropic.Mag.weak q6 q10 _ q25 q9 _ (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) _ _ q39 q40 q34 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :); have q46 := (fun
     (q24 : ¬Tropic.Cmp q6 q25 q9 q7) => have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) q24 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q39 q42) (Tropic.Pack.spot (Nat.pow 25 3)) q43 :); (Tropic.Lin.finish q6 q10 false q9 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.spot (Nat.pow 25 3))))
     (Tropic.Lin.plus _ _ _ _ _ q38 _ q44) 0 (@Tropic.checked q6 q10 _ 25 rfl rfl) q34 :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q34 :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) (Classical.byContradiction q30) q33 (Tropic.Mag.rootMark q6 (Scale.v q2.G)) :); have q52 := (fun (q23 : Tropic.Promo q6 true q7 (fare z p
     (hnatCast j) - x)) => have q48 := (Tropic.Step.cmp_link _ q25 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q47 :); have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ q25 q9 _
     (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) q7 _ (Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) (Classical.byContradiction q46) q34 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q10 _ q25 q7 _
     (Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) _ _ q22 (Tropic.Step.promo_cmp _ _ _ _ q23) q47 (@Tropic.Mag.twoMark q6 _))) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@approx z p j x h)) q48 _ q50 (@Tropic.checked q6 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q21 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q52) :); have q56 := (Tropic.Op.maxComp q6 (x - y) (Tropic.Step.zero q6) q47 :); have q57 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 (max (x - y) 0)
     (Tropic.Step.zero q6)) true q56 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q55 q57) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))
     (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q58 q59) :); have q66 := (fun (q63 : Tropic.Good q6 true true q7) => have q64 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q6 (x - y) (Tropic.Step.zero q6)) q63 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q46) q34 q64 :) :); have q68 := (fun (q4 : ¬Tropic.Promo q6 false q7 (q3 - y)) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) q4 :);
     have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0)) q54 _ q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q18 _ q53) _ q61 :); (Tropic.Lin.finish q6 q10 true q7 true (Tropic.Pack.spot
     (Nat.pow 25 3)) (@Tropic.spot_intro q6 _ 3 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
     (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))))) q62 0 (@Tropic.checked q6 q10 _ 25 rfl rfl) q66 :) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :);
     have q70 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ q25 q9 _ (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) q7 _ (Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) (Classical.byContradiction q46) q34
     (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q10 _ q25 q7 _ (Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) q69 q47 (@Tropic.Mag.twoMark q6 _))) :);
     have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) q71 (Tropic.Step.cmp_link _ q25 _ _ q69 q47) _ q70 q72 :); (Tropic.Mag.finish _ _ q73 :)
   exact Classical.byContradiction q74)

lemma max (hy : z.Digits p k y) (l : y ≤ₐ[z.G.v] x) :
    z.Digits p (max j k) x := by
  rcases le_total k j with a|a
  · rwa [max_eq_left a]
  rw [max_eq_right a]
  refine ⟨h.hp,h.strip, ?_⟩
  have := (z.fare_nat_le (p := p)).mpr a
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := fare z p (hnatCast k)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Op.sub q6 (Max.max (y - x) 0) (y - x)
   let q8 := Tropic.Step.one q6
   let q9 := q3 - x
   let q10 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q3 - y) (Tropic.fork q6 1 (fun h => q8) fun h => q9)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q7) fun h => fare z p
                                      (hnatCast j) - x) (Tropic.fork q6 5 (fun h => x) fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => y) (Tropic.fork q6 8 (fun h => hintCast
     (hnatCast k) * HPrime.log p / hnatCast q2.n) fun h => y - x)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Max.max (y - x) 0) fun h => Tropic.Op.sub q6 (Max.max (y - x) 0) (Tropic.Step.zero q6)) (Tropic.fork q6 12 (fun h =>
     Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 (hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n) (hintCast (hnatCast k) * HPrime.log p / hnatCast q2.n)))) }
   have q11 := Tropic.spot_intro q6 q10 4 (fare z p (hnatCast j) - x) 25 rfl rfl
   have q12 := Tropic.spot_intro q6 q10 6 (hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n) 25 rfl rfl
   have q13 := Tropic.Op.subRow q6 (hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n) x
   have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q6 q10 5 x 25 rfl rfl) _ _ q12 q13
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 9 (y - x) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 5 x 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 7 y 25 rfl rfl) (Tropic.Op.subRow q6 y x)
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 0 _ 25 rfl rfl) y _ (@Tropic.spot_intro q6 q10 7 y 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 8 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ y)) _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q7 _ (@Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 9 (y - x) 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 10 _ 25 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzPlus q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 10 _ 25 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 8 _ 25 rfl rfl) _ _ q12 (@Tropic.Op.subRow q6 _ _)))
   have q19 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
   have q20 := Tropic.spot_intro q6 q10 12 (Tropic.Step.zero q6) 25 rfl rfl
   have q21 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
   have q22 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q20 (Tropic.Step.of_zero _ _ true q21)
   let q25 := Tropic.Step.two q6
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 q9 _ (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) x _ (Tropic.spot_intro q6 q10 5 x 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 8 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ x)) _
     (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 0 _ 25 rfl rfl) y _ (Tropic.spot_intro q6 q10 7 y 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 8 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ y)))
   have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzPlus q6 q10 _ (@Tropic.Lin.rzNeg q6 q10 _ q15) _ (@Tropic.Lin.radd q6 q10 q7 _ (@Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 9 (y - x) 25 rfl rfl) _ _
     (@Tropic.spot_intro q6 q10 10 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q31 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q33 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q8 (And.left q31) (Tropic.Step.cmp_z _ _ _ _ q32)
   have q39 := Tropic.spot_intro q6 q10 10 (Max.max (y - x) 0) 25 rfl rfl
   have q55 := Tropic.spot_intro q6 q10 11 (Tropic.Op.sub q6 (Max.max (y - x) 0) (Tropic.Step.zero q6)) 25 rfl rfl
   have q58 := Tropic.spot_intro q6 q10 13 (Tropic.Op.sub q6 (hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n) (hintCast (hnatCast k) * HPrime.log p / hnatCast q2.n)) 25 rfl rfl
   have q59 := @Iff.mp (fare z p (hnatCast j) ≤ q3) (Tropic.Good q6 true true (Tropic.Op.sub q6 (hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n) (hintCast (hnatCast k) * HPrime.log p / hnatCast q2.n))) (@Tropic.Op.leSub q6 _ _) this
   have q71 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.G) q8 (q3 - y)) (@Iff.refl _) (approx hy)
   have q72 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have q74 := fun (q1 : ¬AlmostEq (Scale.v q2.G) q3 x) => have q30 := (fun (q29 : ¬Tropic.Cmp q6 (Scale.v q2.G) q8 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q30) q33 :); have q36 := (fun (q28 : Tropic.Cmp q6 q25 q9 (q3 - y)) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) _ _
     (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@approx z p k y hy)) (Tropic.Step.cmp_link _ _ _ _ q28 q34) _ (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ _ q8 _
     (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) q9 _ (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) (Classical.byContradiction q30) q33 (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q10 _ q25 q9 _
     (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) q28 q34 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :);
     have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q27) (Tropic.Pack.spot (Nat.pow 25 0)) q37 :);
     have q42 := (fun (q40 : Tropic.Cmp q6 q25 q9 (Max.max (y - x) 0)) => have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) (Tropic.Step.cmp_link _ _ _ _ q40 q34) _
     (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ _ q8 _ (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) q9 _ (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) (Classical.byContradiction q30) q33 (@Tropic.Mag.rootMark q6 _)) _
     (@Tropic.Mag.weak q6 q10 _ q25 q9 _ (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) _ _ q39 q40 q34 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :); have q46 := (fun
     (q24 : ¬Tropic.Cmp q6 q25 q9 q7) => have q43 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) q24 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 10))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q39 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q43 :); (Tropic.Lin.finish q6 q10 false q9 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot
     (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))))
     (Tropic.Lin.plus _ _ _ _ _ q38 _ q44) 0 (@Tropic.checked q6 q10 _ 25 rfl rfl) q34 :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q34 :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) (Classical.byContradiction q30) q33 (Tropic.Mag.rootMark q6 (Scale.v q2.G)) :); have q52 := (fun (q23 : Tropic.Promo q6 false q7 (fare z p
     (hnatCast j) - x)) => have q48 := (Tropic.Step.cmp_link _ q25 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q47 :); have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ q25 q9 _
     (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) q7 _ (Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) (Classical.byContradiction q46) q34 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q10 _ q25 q7 _
     (Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) _ _ q11 (Tropic.Step.promo_cmp _ _ _ _ q23) q47 (@Tropic.Mag.twoMark q6 _))) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@approx z p j x h)) q48 _ q50 (@Tropic.checked q6 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q22 (Tropic.Pack.spot
     (Nat.pow 25 4)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q11 q52) :); have q56 := (Tropic.Op.maxComp q6 (y - x) (Tropic.Step.zero q6) q47 :); have q57 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 (Max.max (y - x) 0)
     (Tropic.Step.zero q6)) true q56 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q55 q57) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))
     (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q58 q59) :); have q66 := (fun (q63 : Tropic.Good q6 true true q7) => have q64 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q6 (y - x) (Tropic.Step.zero q6)) q63 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q46) q34 q64 :) :); have q68 := (fun (q4 : ¬Tropic.Promo q6 true q7 (q3 - y)) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) q4 :);
     have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q54 _ q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q19 _ q53) _ q61 :); (Tropic.Lin.finish q6 q10 true q7 true
     (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q6 _ 3 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4))
     (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))))) q62 0 (@Tropic.checked q6 q10 _ 25 rfl rfl) q66 :) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q68) :); have q70 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ q25 q9 _ (Tropic.spot_intro q6 q10 2 q9 25 rfl rfl) q7 _ (Tropic.spot_intro q6 q10 3 q7 25 rfl rfl)
     (Classical.byContradiction q46) q34 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q10 _ q25 q7 _ (Tropic.spot_intro q6 q10 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) q69 q47
     (@Tropic.Mag.twoMark q6 _))) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 (q3 - y) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q8 25 rfl rfl) q71 (Tropic.Step.cmp_link _ q25 _ _ q69 q47) _ q70 q72 :);
     (Tropic.Mag.finish _ _ q73 :)
   exact Classical.byContradiction q74)

end Digits

variable [PrismAPI] (z)

lemma wall_density (j r) (c : z.Cell p) :
    z.density (z.wall j r) z.earth c = z.runs j * c.height (z.rhythm r c) := by
  (suffices q0 : ∀ (fld : StationField) (kit : Kit fld.K) (L : Type) (n : ℕ), 0 < n → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} (j r : ℕ)
     (c : Atlas.Chip (maps p)), let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he; Atlas.len (Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast j))) (Atlas.earth
     (maps p) L)) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => r * Atlas.Chip.beat c)) (Atlas.earth (maps p) L))) (Atlas.earth (maps p) L) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ fld.K) * Nat.cast
     (Nat.card L) * Nat.cast n * Nat.cast n) = Nat.cast j / Nat.cast n * (Nat.cast ((fun c => r * Atlas.Chip.beat c) c) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast n) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q5 := z.k
      let q15 := z.toSettings
      let q16 := q15.L
      let q30 := fixed ℝ
      let q84 := chip z p
      let q85 := parcel z p q16
      let q86 : (soil z p) := wall z j r
      let q87 : (Land z p q16) := earth z
      have q88 := @density._proof_1 qi1 z p q16 q86 q87 c
      let q89 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q84 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q85 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q85 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q15.n) q15.bar) (maps z)) q16) q86) q87) c) q30 q88
      let q90 := q89 / Cell.freq c
      have q91 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q90 (area z)
      have q92 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q89 (Cell.freq c)
      let q101 : (Wind z p) := ballast z (hnatCast j)
      let q102 : (Wind z p) := stroke z r
      have q103 := @instMaxLand._proof_1 qi1 z p q16 (Wind.blow q101 q87) (Wind.blow q102 q87)
      have q104 := @Rod.send._proof_1 qi1 z p q16 q16 (Wind.pen q101) q87
      let q112 := rods z p q16 q16
      have q118 := @Rod.send._proof_1 qi1 z p q16 q16 (Wind.pen q102) q87
      let q119 : (Obj.El (Pulse z p)) := rhythm z r
      let q137 : (Hy ℝ) := hnatCast q15.n
      let q138 := hcard q16
      let q139 : (Hy ℝ) := hnatCast q138
      let q140 := NF.dg q5 * q139
      have q141 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q139
      let q156 := ieval q119 c
      have q157 := @instMulHy._proof_1 ℝ Real.instMul (runs z j) (Cell.height c q156)
      have q158 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast j) q137
      let q163 : (Hy ℝ) := hnatCast q156
      let q164 := q163 * Cell.tick c
      let q165 := q164 / Cell.freq c
      have q166 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q165 q137
      have q167 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q164 (Cell.freq c)
      have q168 := @instMulHy._proof_1 ℝ Real.instMul q163 (Cell.tick c)
      have q232 := fun (q1 : ShelfModel.Stage) => have q230 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q228 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q226 := (fun (q8 : Reidx q6.stage) (q9 : (i : ShelfModel.Sample) → Kit (q2 (q6.run (q8.run i))).K) (q10 : Rep q8.stage z.kit q9) => have q224 := (fun (q11 : Reidx q8.stage) (q12 : ∀ (i : ShelfModel.Sample), q9 (q11.run i) = q9
        (q11.run i)) => have q222 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q11.stage q16 q13) => have q220 := (fun (q17 : Reidx q11.stage) (q18 : ∀ (i : ShelfModel.Sample), q13 (q17.run i) = q13 (q17.run i)) =>
        have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q11) q17 :); have q218 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q17.stage q15.n q19) => have q216 := (fun (q21 : Reidx q17.stage)
        (q22 : ∀ (i : ShelfModel.Sample), q19 (q21.run i) = q19 (q21.run i)) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage ℕ 0) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15.n _ (fun i => q19 (q21.run i)) q23 (Rep.reidx q20 q21) :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :); have q214 := (fun
        (q26 : Reidx q21.stage) (q27 : ∀ (i : ShelfModel.Sample), 0 < q19 (q21.run (q26.run i))) => have q39 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q17) q21) q26 :); have q212 := (fun (q28 : ShelfModel.Sample → ℝ)
        (q29 : Rep q26.stage q15.bar q28) => have q210 := (fun (q31 : Reidx q26.stage) (q32 : ∀ (i : ShelfModel.Sample), q28 (q31.run i) = q28 (q31.run i)) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx q33 q21) q26) q31 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run i)))))))) (@Transfer.Prog.models_empty q31.stage) q34 :);
        have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q35 :); have q47 := (Rep.reidx (Rep.reidx (Rep.reidx q20 q21) q26) q31 :); have q208 := (fun (q37 : Reidx q31.stage)
        (q38 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run i))))))))).K) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _
        (fun i => q13 (q17.run (q21.run (q26.run (q31.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q39 q31) q37) :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q40 :);
        have q206 := (fun (q42 : Reidx q37.stage) (q43 : ∀ (i : ShelfModel.Sample), Finite (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run i)))))))) => have q50 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q31) q37) q42 :);
        have q204 := (fun (q44 : Reidx q42.stage) (q45 : ∀ (i : ShelfModel.Sample), Nonempty (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run i))))))))) => have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run i))))))))))) (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q34 q37) q42) q44) :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q47 q37) q42) q44 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15.n _ (fun i => q19 (q21.run (q26.run (q31.run
        (q37.run (q42.run (q44.run i))))))) q46 q48 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q15.bar _ (fun i => q28 (q31.run (q37.run (q42.run (q44.run i))))) q49 (Rep.reidx q50 q44) :);
        have q52 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q51 :); have q203 := (fun (q53 : Reidx q44.stage) (q54 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q6.run (q8.run
        (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run i)))))))))))) p (q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run i)))))))) (q28 (q31.run (q37.run (q42.run (q44.run
        (q53.run i))))))) (q55 : Rep q53.stage (maps z) q54) => have q60 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q34 q37) q42) q44) q53 :); have q201 := (fun (q56 : Reidx q53.stage)
        (q57 : ∀ (i : ShelfModel.Sample), q54 (q56.run i) = q54 (q56.run i)) => have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run
        (q42.run (q44.run (q53.run (q56.run i))))))))))))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q60 q56) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15.n _ (fun i => q19 (q21.run (q26.run (q31.run
        (q37.run (q42.run (q44.run (q53.run (q56.run i))))))))) q61 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q48 q53) q56) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q15.bar _ (fun i => q28 (q31.run (q37.run (q42.run
        (q44.run (q53.run (q56.run i))))))) q62 (@Rep.reidx _ q30 _ _ _ (@Rep.reidx _ q30 _ _ _ (Rep.reidx q50 q44) q53) q56) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
        (maps z) _ (fun i => q54 (q56.run i)) q63 (@Rep.reidx _ _ _ _ q54 q55 q56) :); have q99 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q39 q31) q37) q42) q44) q53) q56 :);
        have q199 := (fun (q58 : ShelfModel.Sample → Nat.Primes) (q59 : Rep q56.stage p q58) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q58 q64 q59 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
        (@atlas._proof_1 qi1 z p) _ q65 :); have q67 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q66 q66 :); have q198 := (fun (q68 : Reidx q56.stage) (q69 : ∀ (i : ShelfModel.Sample), q54 (q56.run (q68.run i)) (q58
        (q68.run i)) = q54 (q56.run (q68.run i)) (q58 (q68.run i))) => have q74 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run
        (q44.run (q53.run (q56.run (q68.run i)))))))))))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
        q58 (q68.run i)) q74 (Rep.reidx q59 q68) :); have q76 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q48 q53) q56) q68 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15.n _ (fun i => q19 (q21.run
        (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run i)))))))))) q75 q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q15.bar _ (fun i => q28 (q31.run (q37.run (q42.run (q44.run (q53.run
        (q56.run (q68.run i)))))))) q77 (@Rep.reidx _ q30 _ _ _ (@Rep.reidx _ q30 _ _ _ (@Rep.reidx _ q30 _ _ _ (Rep.reidx q50 q44) q53) q56) q68) :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q54 (q56.run (q68.run i))) q78 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q54 q55 q56) q68) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q79 :); have q196 := (fun (q70 : ShelfModel.Sample → ℕ) (q71 : Rep q68.stage j q70) => have q194 := (fun (q72 : ShelfModel.Sample → ℕ) (q73 : Rep q68.stage r q72) => have q193 := (fun
        (q81 : Reidx q68.stage) (q82 : (i : ShelfModel.Sample) → Atlas.Chip (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run (q81.run i))))) (q83 : Rep q81.stage c q82) => have q93 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))) (@Transfer.Prog.models_empty q81.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) q81) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q58 (q68.run (q81.run i))) q93 (Rep.reidx
        (Rep.reidx q59 q68) q81) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15.n _ (fun i => q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))) q94
        (@Rep.reidx _ _ _ _ _ q76 q81) :); have q96 := (Rep.reidx (@Rep.reidx _ q30 _ _ _ (@Rep.reidx _ q30 _ _ _ (@Rep.reidx _ q30 _ _ _ (Rep.reidx q50 q44) q53) q56) q68) q81 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q30 _ q15.bar _ (fun i => q28 (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))) q95 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)
        (atlases z) _ (maps z) _ (fun i => q54 (q56.run (q68.run (q81.run i)))) q97 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q54 q55 q56) q68) q81) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q16 _ (fun i => q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))) q98 (Rep.reidx (Rep.reidx q99 q68) q81) :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q70 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q71 q81) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt j) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast j) _ (fun i => Nat.cast (q70 (q81.run i))) q98 q106 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ballast._proof_1 qi1 z p (hnatCast j)) _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q15.L _ (fun i => q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run
        (q56.run (q68.run (q81.run i)))))))))))) q98 (Rep.reidx (Rep.reidx q99 q68) q81) :); have q110 := (@Transfer.Prog.models_push q81.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q15.n) q15.bar) (maps z)) q16) q101 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run
        (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))⟩, q58 (q68.run (q81.run i))⟩, q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))⟩, q28 (q31.run (q37.run (q42.run
        (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))⟩, q54 (q56.run (q68.run (q81.run i)))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))⟩) (fun i =>
        Atlas.ballast (Nat.cast (q70 (q81.run i)))) q109 q108 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.pen._proof_1 qi1 z p q101) _ q110 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q16 _ (fun i => q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))) q100 (Rep.reidx (Rep.reidx q99 q68) q81) :);
        have q114 := (@Transfer.Prog.models_push q81.stage ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q112 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q15.n) q15.bar) (maps z)) q16) q16) (Wind.pen q101) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run (q17.run
        (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))⟩, q58 (q68.run (q81.run i))⟩, q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run
        (q81.run i))))))))))⟩, q28 (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))⟩, q54 (q56.run (q68.run (q81.run i)))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run
        (q56.run (q68.run (q81.run i)))))))))))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))⟩) (fun i => Atlas.Wind.pen (Atlas.ballast (Nat.cast (q70
        (q81.run i))))) q113 q111 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 z p q16) _ q100 :); have q116 := (@Transfer.Prog.models_push q81.stage
        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q85 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ =>
        Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q112 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q15.n) q15.bar) (maps z)) q16) q16) (Wind.pen q101)) q87 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))⟩, q58 (q68.run (q81.run i))⟩, q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run
        (q81.run i))))))))))⟩, q28 (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))⟩, q54 (q56.run (q68.run (q81.run i)))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run
        (q56.run (q68.run (q81.run i)))))))))))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))⟩, Atlas.Wind.pen (Atlas.ballast (Nat.cast (q70 (q81.run i))))⟩) (fun i =>
        Atlas.earth (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run (q81.run i)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))) q114 q115 :);
        have q117 := (@Transfer.Prog.models_push q81.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q85 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q15.n) q15.bar) (maps z)) q16) (Wind.blow q101 q87) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run (q17.run
        (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))⟩, q58 (q68.run (q81.run i))⟩, q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run
        (q81.run i))))))))))⟩, q28 (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))⟩, q54 (q56.run (q68.run (q81.run i)))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run
        (q56.run (q68.run (q81.run i)))))))))))⟩) (fun i => Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q70 (q81.run i))))) (Atlas.earth (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run (q81.run i)))) (q13 (q17.run (q21.run
        (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))))) q100 (Transfer.Prog.rep_read _ _ _ _ _ q104 _ q116) :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@rhythm._proof_1 qi1 z p r) _
        (@Transfer.Prog.models_push _ _ _ _ _ r _ _ q98 (@Rep.reidx _ _ _ r q72 q73 q81)) :); have q121 := (@Transfer.Prog.models_push q81.stage
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) (Pulse z p) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q15.n) q15.bar) (maps z)) q119 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run
        (q53.run (q56.run (q68.run (q81.run i))))))))))))))⟩, q58 (q68.run (q81.run i))⟩, q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))⟩, q28 (q31.run (q37.run (q42.run (q44.run
        (q53.run (q56.run (q68.run (q81.run i))))))))⟩, q54 (q56.run (q68.run (q81.run i)))⟩) (fun i c => q72 (q81.run i) * Atlas.Chip.beat c) q98 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
        (@gust._proof_1 qi1 z p q119) _ q121 :); have q123 := (@Transfer.Prog.models_push q81.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q15.n) q15.bar) (maps z)) q16) q102 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run
        (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))⟩, q58 (q68.run (q81.run i))⟩, q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))⟩, q28 (q31.run (q37.run (q42.run
        (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))⟩, q54 (q56.run (q68.run (q81.run i)))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))⟩) (fun i =>
        Atlas.gust fun c => q72 (q81.run i) * Atlas.Chip.beat c) q109 q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.pen._proof_1 qi1 z p q102) _ q123 :); have q125 := (@Transfer.Prog.models_push q81.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q112
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q15.n) q15.bar) (maps z)) q16) q16) (Wind.pen q102) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run
        (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))⟩, q58 (q68.run (q81.run i))⟩, q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))⟩, q28 (q31.run
        (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))⟩, q54 (q56.run (q68.run (q81.run i)))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run
        (q81.run i)))))))))))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))⟩) (fun i => Atlas.Wind.pen (Atlas.gust fun c => q72
        (q81.run i) * Atlas.Chip.beat c)) q113 q124 :); have q126 := (@Transfer.Prog.models_push q81.stage
        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q85 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ =>
        Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q112 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q15.n) q15.bar) (maps z)) q16) q16) (Wind.pen q102)) q87 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run
        (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))⟩, q58 (q68.run (q81.run i))⟩, q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run
        (q81.run i))))))))))⟩, q28 (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))⟩, q54 (q56.run (q68.run (q81.run i)))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run
        (q56.run (q68.run (q81.run i)))))))))))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))⟩, Atlas.Wind.pen (Atlas.gust fun c => q72
        (q81.run i) * Atlas.Chip.beat c)⟩) (fun i => Atlas.earth (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run (q81.run i)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run
        (q81.run i))))))))))))) q125 q115 :); have q127 := (@Transfer.Prog.models_push q81.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q85 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q85 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q15.n) q15.bar) (maps z)) q16) (Wind.blow q101 q87)) (Wind.blow q102 q87) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run
        (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))⟩, q58 (q68.run (q81.run i))⟩, q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run
        (q56.run (q68.run (q81.run i))))))))))⟩, q28 (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))⟩, q54 (q56.run (q68.run (q81.run i)))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run
        (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))⟩, Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q70 (q81.run i))))) (Atlas.earth (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run (q81.run i)))) (q13 (q17.run
        (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))))⟩) (fun i => Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => q72 (q81.run i) * Atlas.Chip.beat c)) (Atlas.earth (q54
        (q56.run (q68.run (q81.run i))) (q58 (q68.run (q81.run i)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))))) q117
        (Transfer.Prog.rep_read _ _ _ _ _ q118 _ q126) :); have q128 := (@Transfer.Prog.models_push q81.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q85 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q15.n) q15.bar) (maps z)) q16) q86 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run
        (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))⟩, q58 (q68.run (q81.run i))⟩, q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))⟩, q28 (q31.run (q37.run (q42.run
        (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))⟩, q54 (q56.run (q68.run (q81.run i)))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))⟩) (fun i =>
        Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q70 (q81.run i))))) (Atlas.earth (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run (q81.run i)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run
        (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => q72 (q81.run i) * Atlas.Chip.beat c)) (Atlas.earth (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run (q81.run i))))
        (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))) q100 (Transfer.Prog.rep_read _ _ _ _ _ q103 _ q127) :); have q129 := (@Transfer.Prog.models_push q81.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q85 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q85 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q15.n) q15.bar) (maps z)) q16) q86) q87 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run (q17.run (q21.run
        (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))⟩, q58 (q68.run (q81.run i))⟩, q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run
        (q81.run i))))))))))⟩, q28 (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))⟩, q54 (q56.run (q68.run (q81.run i)))⟩, q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run
        (q56.run (q68.run (q81.run i)))))))))))⟩, Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q70 (q81.run i))))) (Atlas.earth (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run (q81.run i)))) (q13 (q17.run
        (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => q72 (q81.run i) * Atlas.Chip.beat c)) (Atlas.earth (q54 (q56.run (q68.run
        (q81.run i))) (q58 (q68.run (q81.run i)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))⟩) (fun i => Atlas.earth (q54 (q56.run (q68.run (q81.run i))) (q58
        (q68.run (q81.run i)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))) q128 q115 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q84 _ c _ q82 q129 q83 :); have q131 := (@Transfer.Prog.models_empty q81.stage :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q130 :); have q133 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q30 _ q89 _ (fun i => Atlas.len (Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q70 (q81.run i))))) (Atlas.earth (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run (q81.run i)))) (q13 (q17.run (q21.run
        (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => q72 (q81.run i) * Atlas.Chip.beat c)) (Atlas.earth (q54 (q56.run (q68.run
        (q81.run i))) (q58 (q68.run (q81.run i)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))) (Atlas.earth (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run
        (q81.run i)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))) (q82 i)) q131 q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Cell.freq._proof_1 qi1 z p c) _ (@Transfer.Prog.models_push _ _ _ q84 _ c _ q82 q98 q83) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q82 i)).b) q133 q134 :);
        have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q90 _ (fun i => Atlas.len (Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q70 (q81.run i))))) (Atlas.earth (q54 (q56.run (q68.run (q81.run i)))
        (q58 (q68.run (q81.run i)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => q72
        (q81.run i) * Atlas.Chip.beat c)) (Atlas.earth (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run (q81.run i)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run
        (q81.run i))))))))))))))) (Atlas.earth (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run (q81.run i)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))))
        (q82 i) / (Atlas.Chip.cell (q82 i)).b) (@Transfer.Prog.models_empty q81.stage) (Transfer.Prog.rep_read _ _ _ _ _ q92 _ q135) :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q5 _ _ q131 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) q81)) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2
        (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))).K)) q131 q142 :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q16) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q16 _ _ q131 (Rep.reidx (Rep.reidx q99 q68) q81)) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q138 _ (fun i => Nat.card (q13 (q17.run (q21.run (q26.run
        (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))) q131 q144 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q138) _ q145 :);
        have q147 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q139 _ (fun i => Nat.cast (Nat.card (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))))) q143 q146 :);
        have q148 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q140 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run
        (q81.run i))))))))))))))).K) * Nat.cast (Nat.card (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))))) q131 (Transfer.Prog.rep_read _ _ _ _ _ q141 _ q147) :);
        have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q15.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q131 (@Rep.reidx _ _ _ _ _ q76 q81)) :); have q150 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q30 _ q137 _ (fun i => Nat.cast (q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))) q148 q149 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q140 q137) _ q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run
        (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))))).K) * Nat.cast (Nat.card (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run
        (q81.run i))))))))))))) * Nat.cast (q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))) q131 q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q137 _
        (fun i => Nat.cast (q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))) q152 q149 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul
        (ent z) q137) _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run
        (q53.run (q56.run (q68.run (q81.run i))))))))))))))).K) * Nat.cast (Nat.card (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))))) * Nat.cast (q19 (q21.run (q26.run
        (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i))))))))))) * Nat.cast (q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))) q136 q154 :);
        have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast j) _ q105 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (hnatCast j) _ (fun i => Nat.cast (q70 (q81.run i))) q131 q159 :);
        have q161 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q137 _ (fun i => Nat.cast (q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))) q160 q149 :);
        have q162 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (runs z j) _ (fun i => Nat.cast (q70 (q81.run i)) / Nat.cast (q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run
        (q81.run i)))))))))))) q131 (Transfer.Prog.rep_read _ _ _ _ _ q158 _ q161) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q84 _ (fun i => Atlas.Chip (q54 (q56.run (q68.run (q81.run i)))
        (q58 (q68.run (q81.run i))))) q131 (@Transfer.Prog.rep_readType _ _ _ _ _ q98) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q169
        (@Transfer.tr_std q81.stage Type ℕ) :); have q171 := (@Transfer.Prog.models_push q81.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q84 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q84) (fixed ℕ)) q119 (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q54 (q56.run (q68.run (q81.run i))) (q58 (q68.run
        (q81.run i))))⟩, ℕ⟩) (fun i c => q72 (q81.run i) * Atlas.Chip.beat c) q170 q120 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q84 _ c _ q82 q171 q83 :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q84 (fixed ℕ) q119 c) _ q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q156 _ (fun i => q72 (q81.run i) * Atlas.Chip.beat (q82 i)) q131 q173 :);
        have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q156) _ q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q163 _ (fun i => Nat.cast (q72 (q81.run i) * Atlas.Chip.beat
        (q82 i))) q131 q175 :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.tick._proof_1 qi1 z p c) _ (@Transfer.Prog.models_push _ _ _ q84 _ c _ q82 q98 q83) :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _
        (Cell.tick c) _ (fun i => (Atlas.Chip.P (q82 i)).μ) q176 q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q164 _ (fun i => Nat.cast (q72 (q81.run i) * Atlas.Chip.beat (q82 i)) * (Atlas.Chip.P (q82 i)).μ) q131
        (Transfer.Prog.rep_read _ _ _ _ _ q168 _ q178) :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q82 i)).b) q179 q134 :); have q181 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q30 _ q165 _ (fun i => Nat.cast (q72 (q81.run i) * Atlas.Chip.beat (q82 i)) * (Atlas.Chip.P (q82 i)).μ / (Atlas.Chip.cell (q82 i)).b) q131 (Transfer.Prog.rep_read _ _ _ _ _ q167 _ q180) :);
        have q182 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q137 _ (fun i => Nat.cast (q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))) q181 q149 :);
        have q183 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (Cell.height c q156) _ (fun i => Nat.cast (q72 (q81.run i) * Atlas.Chip.beat (q82 i)) * (Atlas.Chip.P (q82 i)).μ / (Atlas.Chip.cell (q82 i)).b / Nat.cast (q19 (q21.run
        (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run i)))))))))))) q162 (Transfer.Prog.rep_read _ _ _ _ _ q166 _ q182) :); have q184 := (Transfer.tr_eq _ _ (density z q86 q87 c) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q155) (Transfer.Prog.rep_read _ _ _ _ _ q157 _ q183) :);
        have q191 : (∀ (q185 : ShelfModel.Sample), let a₀ := q54 (q56.run (q68.run (q81.run q185))) (q58 (q68.run (q81.run q185))); let this := q38 (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run q185)))))); let this := q43 (q44.run
          (q53.run (q56.run (q68.run (q81.run q185))))); let this := Fintype.ofFinite (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run q185)))))))))))); let this := q45 (q53.run
          (q56.run (q68.run (q81.run q185)))); Atlas.len (Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q70 (q81.run q185))))) (Atlas.earth (q54 (q56.run (q68.run (q81.run q185))) (q58 (q68.run (q81.run q185))))
          (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run q185)))))))))))))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => q72 (q81.run q185) * Atlas.Chip.beat c)) (Atlas.earth
          (q54 (q56.run (q68.run (q81.run q185))) (q58 (q68.run (q81.run q185)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run q185))))))))))))))) (Atlas.earth (q54 (q56.run
          (q68.run (q81.run q185))) (q58 (q68.run (q81.run q185)))) (q13 (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run q185))))))))))))) (q82 q185) / (Atlas.Chip.cell
          (q82 q185)).b / (Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q17.run (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run q185))))))))))))))).K) * Nat.cast (Nat.card (q13 (q17.run
          (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run q185))))))))))))) * Nat.cast (q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run
          (q81.run q185))))))))))) * Nat.cast (q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run q185)))))))))))) = Nat.cast (q70 (q81.run q185)) / Nat.cast (q19 (q21.run (q26.run (q31.run
          (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run q185))))))))))) * (Nat.cast ((fun c => q72 (q81.run q185) * Atlas.Chip.beat c) (q82 q185)) * (Atlas.Chip.P (q82 q185)).μ / (Atlas.Chip.cell (q82 q185)).b / Nat.cast
          (q19 (q21.run (q26.run (q31.run (q37.run (q42.run (q44.run (q53.run (q56.run (q68.run (q81.run q185))))))))))))) := (fun (q185 : ShelfModel.Sample) => let q186 := (q56.run (q68.run (q81.run q185)) :); let q187 := (q44.run
        (q53.run q186) :); let q188 := (q42.run q187 :); let q189 := (q31.run (q37.run q188) :); (@q0 _ (q9 (q11.run (q17.run (q21.run (q26.run q189))))) _ _ (q27 q189) (q28 q189) (q38 q188) (q43 q187) (q45 (q53.run q186)) (q54 q186) (q58
        (q68.run (q81.run q185))) (q70 (q81.run q185)) (q72 (q81.run q185)) (q82 q185) :) :); (Transfer.doneBase q81.stage _ (Transfer.finish _ _ q184 q191) :) :); (Transfer.discharge _ _ q84 _ _ q80 q193 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68.stage Type ℕ) q194 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68.stage Type ℕ) q196 :) :); (Transfer.dischargeProof _ _ _ rfl _ q67 q198 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56.stage Type Nat.Primes) q199 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q54 q54 q55 q55) q201 :) :); (Transfer.discharge _ _
        (atlases z) _ _ q52 q203 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty q15) _ (@Transfer.tr_nonempty _ q16 _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q39 q31) q37) q42)) q204 :) :); (Transfer.dischargeProof _ _ _
        (Settings.finite q15) _ (Transfer.tr_fact (IsHFinite q16) _ q41) q206 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q36 q208 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q29 q29) q210 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage Type ℝ) q212 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos q15) _ q25 q214 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q20 q20) q216 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type ℕ) q218 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q14 q14) q220 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage (Type 1) Type) q222 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q9 q9 q10 q10) q224 :) :);
        (Transfer.discharge _ _ (NF.kits q5) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q6))) q226 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q228 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q230 :)
      exact Transfer.doneClose _ _ q232); clear p wall_density j r c; intro fld kit L n hn bar _ _ _ maps p j r c a₀ _ _ _ _)
  rw [Atlas.len]
  simp only [_root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_shift, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_inf, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.pull_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_sup, _root_.OAI.NumberTheory.RankCircuits.WPrism.len_lanes, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.crates.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sup_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ballast.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.send_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.penNib_le, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.mul_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.wind_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sea.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.inf_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_inj, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.inv_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.gust.eq_1, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_unshift, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_le, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.earth.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.pointLe, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.earth, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.gust, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sea, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ballast, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.crates,zpow_natCast]
  rw [← crate,length_crate]
  have hd : (Module.finrank ℚ fld.K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp

lemma wall_vol (h : z.Digits p j x) :
    z.vol (z.wall (p := p) j 8) z.earth =ₐ[z.G.v] (2*z.bar) * x := by
  rw [show (2*z.bar) * x = p.log * (x / p.log * (2*z.bar)) by
    have := p.log_pos.ne'; field_simp]
  have hp := h.hp; have hx := h.strip
  refine z.vol_constant hp (by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.toSettings
                                let q3 := x / HPrime.log p
                                have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q5 := q2.bar
                                let q6 := 2 * q5
                                let q7 := q3 * q6
                                have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                let q10 := Tropic.Step.one q9
                                have q11 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.u) q5 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                have q12 := Tropic.Step.cmp_link q9 (Scale.v q2.r) q5 q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                have q14 := Tropic.Step.inv_good q9 (HPrime.log p) (Tropic.Op.inv q9 (HPrime.log p)) rfl false false
                                let q16 := Scale.v q2.G
                                let q19 : (Tropic.Basis q9) := { base := 21, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => q7) (Tropic.fork q9 2 (fun h => HPrime.log p) fun h =>
                                                                   Tropic.Op.inv q9 (HPrime.log p))) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => x) fun h => q3) (Tropic.fork q9 6 (fun h => q6) fun h => q5))) (Tropic.fork q9 11
                                  (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q9 (Scale.v q2.h)) (Tropic.fork q9 10 (fun h => q16) fun h => Tropic.Step.cost q9 q16)) (Tropic.fork q9 13
                                  (Tropic.fork q9 12 (fun h => Tropic.Op.sub q9 x q5) fun h => Tropic.Op.inv q9 2) (Tropic.fork q9 14 (fun h => 1 / 2) fun h => Tropic.Op.sub q9 (1 / 2) (HPrime.log p)))) }
                                have q20 := Tropic.spot_intro q9 q19 2 (HPrime.log p) 21 rfl rfl
                                have q21 := Tropic.spot_intro q9 q19 3 (Tropic.Op.inv q9 (HPrime.log p)) 21 rfl rfl
                                have q22 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Op.inv q9 (HPrime.log p))
                                let q24 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q16 (Scale.v q2.r)) (Scale.v q2.h)
                                have q31 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q24 _ _ (@Tropic.Mag.rootMark q9 q24))
                                have q32 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 7 q5 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 0 q10 21 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11) q31
                                let q34 := Tropic.Step.two q9
                                have q36 := Tropic.spot_intro q9 q19 12 (Tropic.Op.sub q9 x q5) 21 rfl rfl
                                have q37 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 x q5)) (Tropic.Op.leSub q9 x q5) (And.right hx)
                                have q53 := Tropic.Op.scaleMul q9 2 q5 q6 1 2 rfl (Tropic.Op.castRow q9 2)
                                have q54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q19 6 q6 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 7 q5 21 rfl rfl) _ _ q53
                                have q55 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q54)
                                have q65 := Tropic.spot_intro q9 q19 13 (Tropic.Op.inv q9 2) 21 rfl rfl
                                have q66 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                have q67 := Tropic.Lin.rscale _ _ _ _ q65 _ _ (Tropic.spot_intro q9 q19 0 q10 21 rfl rfl) _ _ q66
                                have q68 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q10 2) (Tropic.Op.oneRow q9)
                                have q69 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q19 14 (1 / 2) 21 rfl rfl) _ _ q65 _ _ q68
                                have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q69 2) _ (@Tropic.Lin.rzTimes q9 q19 _ (@Tropic.Lin.radd q9 q19 _ _ (@Tropic.spot_intro q9 q19 15 _ 21 rfl rfl) _ _ q20 _ _
                                  (Tropic.spot_intro q9 q19 14 (1 / 2) 21 rfl rfl) (@Tropic.Op.subRow q9 _ _)) 2)
                                have q71 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q67 _ q70)
                                have q73 := Tropic.spot_intro q9 q19 15 (Tropic.Op.sub q9 (1 / 2) (HPrime.log p)) 21 rfl rfl
                                have q74 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q9 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                have q75 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q73 q74) 2
                                have q78 := fun (q64 : ¬Tropic.Cmp q9 q34 q10 (HPrime.log p)) => have q72 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))
                                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q64) 2 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ q71 _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q75) :);
                                  (Tropic.Lin.finish q9 q19 true q10 true (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q9 q19 0 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 21 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 21 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 13)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 21 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) 2))) q76 0 (@Tropic.checked q9 q19 _ 21 rfl rfl) (Tropic.Step.pos_one q9) :)
                                have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q10 21 rfl rfl) _ _ q20 (Classical.byContradiction q78) q12 (Tropic.Mag.twoMark q9 q24)
                                have q81 := Tropic.checked q9 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4))
                                  (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 21 7)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))))) 21 rfl rfl
                                have q83 := Tropic.spot_intro q9 q19 8 (Scale.v q2.h) 21 rfl rfl
                                have q84 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q19 0 q10 21 rfl rfl)
                                have q85 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q19 9 _ 21 rfl rfl) (@Tropic.Mag.rightMark q9 q24 _ _ (@Tropic.Mag.rootMark q9 q24))
                                have q86 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.r) (Scale.v q2.h) q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                have q87 := Tropic.Mag.weak _ _ _ q34 _ _ q83 _ _ (@Tropic.spot_intro q9 q19 9 _ 21 rfl rfl) (Tropic.Step.cost_lb q9 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q86) (Tropic.Mag.twoMark q9 q24)
                                have q88 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q84) _ (Tropic.Mag.plus _ _ _ _ q85 _ q87)
                                have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q10 21 rfl rfl) _ _ q83 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q12 _ q88 (@Tropic.checked q9 q19 _ 21 rfl rfl)
                                have q90 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q24 _ _ (@Tropic.Mag.rootMark q9 q24))
                                have q91 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q19 11 _ 21 rfl rfl) q90
                                have q92 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.h) q16 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                have q93 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q9 q19 10 q16 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q19 11 _ 21 rfl rfl) (Tropic.Step.cost_lb q9 q16) (Tropic.Step.cmp_z _ _ _ _ q92)
                                  (Tropic.Mag.twoMark q9 q24)
                                have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q84) _ (Tropic.Mag.plus _ _ _ _ q91 _ q93)
                                have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q10 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 10 q16 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                  (@Settings.on_h q2))) q12 _ q94 (@Tropic.checked q9 q19 _ 21 rfl rfl)
                                have q97 := fun (q1 : ¬Scale.Mod q2.G q7) => have q18 := (fun (q13 : Tropic.Good q9 false false (HPrime.log p)) => have q15 := (Tropic.Step.prod_right _ x _ q3 (Tropic.Op.divRow q9 x (HPrime.log p))
                                  (Iff.mpr q14 q13) :); (Tropic.Step.cmp_z q9 q16 q7 q10 q1 (Tropic.Step.prod_left q9 q3 q6 q7 rfl q15) :) :); have q23 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q20 _ _ q21 q22 q18) :);
                                  have q27 := (fun (q25 : Tropic.Good q9 false false q3) => Tropic.Step.cmp_z q9 q16 q7 q10 q1 (Tropic.Step.prod_left q9 q3 q6 q7 rfl q25) :); have q28 := (Tropic.Mag.ofMul _ _ _ _
                                  (Tropic.spot_intro q9 q19 4 x 21 rfl rfl) _ _ q21 _ _ (Tropic.spot_intro q9 q19 5 q3 21 rfl rfl) (Tropic.Op.divRow q9 x (HPrime.log p)) q27 :); have q29 := (Tropic.Mag.plus _ _ _ _
                                  (Tropic.Mag.ofUnit _ _ q24 _ q28) _ (@Tropic.Mag.ofUnit q9 q19 q24 _ (@Tropic.Mag.ofMul q9 q19 q3 _ (Tropic.spot_intro q9 q19 5 q3 21 rfl rfl) q6 _ (@Tropic.spot_intro q9 q19 6 q6 21 rfl rfl) q7 _
                                  (@Tropic.spot_intro q9 q19 1 q7 21 rfl rfl) rfl (@Tropic.Step.cmp_z q9 q16 q7 q10 q1))) :); have q30 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q23) _ q29 :); have q43 := (fun
                                  (q40 : Tropic.Good q9 true true x) => have q41 := (Tropic.Step.prod_left q9 x (Tropic.Op.inv q9 (HPrime.log p)) q3 (Tropic.Op.divRow q9 x (HPrime.log p)) (Tropic.Step.sign_zero q9 x (And.left hx) q40) :);
                                  (Tropic.Step.cmp_z q9 q16 q7 q10 q1 (Tropic.Step.prod_left q9 q3 q6 q7 rfl q41) :) :); have q45 := (fun (q33 : ¬Tropic.Cmp q9 q34 x q5) => have q35 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                  (Tropic.spot_intro q9 q19 7 q5 21 rfl rfl) q33 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))
                                  (Tropic.Lin.ofGood _ _ _ x _ _ _ q36 q37) :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q19 _ x _ (@Tropic.Lin.radd q9 q19 _ _ (@Tropic.spot_intro q9 q19 12 _ 21 rfl rfl) q5 _
                                  (Tropic.spot_intro q9 q19 7 q5 21 rfl rfl) x _ (Tropic.spot_intro q9 q19 4 x 21 rfl rfl) (@Tropic.Op.subRow q9 x q5))) _ q38 :); (Tropic.Lin.finish q9 q19 true x true (Tropic.Pack.spot (Nat.pow 21 4))
                                  (Tropic.spot_intro q9 q19 4 x 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))) q39 0 (@Tropic.checked q9 q19 _ 21 rfl rfl) q43 :) :);
                                  have q49 := (fun (q46 : Tropic.Good q9 false false x) => have q47 := (Tropic.Step.prod_left q9 x (Tropic.Op.inv q9 (HPrime.log p)) q3 (Tropic.Op.divRow q9 x (HPrime.log p)) q46 :);
                                  (Tropic.Step.cmp_z q9 q16 q7 q10 q1 (Tropic.Step.prod_left q9 q3 q6 q7 rfl q47) :) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 4 x 21 rfl rfl) _ _
                                  (Tropic.spot_intro q9 q19 7 q5 21 rfl rfl) (Classical.byContradiction q45) q49 (Tropic.Mag.twoMark q9 q24) :); have q51 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q32 2) _ q50 :);
                                  have q60 := (fun (q58 : Tropic.Good q9 false false q6) => Tropic.Step.cmp_z q9 q16 q7 q10 q1 (Tropic.Step.prod_right q9 q3 q6 q7 rfl q58) :); have q62 := (fun (q52 : ¬Tropic.Cmp q9 q34 q6 q5) =>
                                  have q56 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q19 7 q5 21 rfl rfl) q52 :); have q57 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q56 2 :);
                                  (Tropic.Lin.finish q9 q19 false q6 true (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro q9 q19 6 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                  (Tropic.Pack.spot (Nat.pow 21 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 7)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) 2))
                                  (Tropic.Lin.plus _ _ _ _ _ q55 _ q57) 0 (@Tropic.checked q9 q19 _ 21 rfl rfl) q60 :) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 6 q6 21 rfl rfl) _ _
                                  (Tropic.spot_intro q9 q19 7 q5 21 rfl rfl) (Classical.byContradiction q62) q60 (Tropic.Mag.twoMark q9 q24) :); have q80 := (Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.plus _ _ _ _ q63 _ q79) :);
                                  have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q10 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 1 q7 21 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q30 _ q80) q81 :);
                                  have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q89) q95 :); (Tropic.Mag.finish _ _ q96 :)
                                exact Classical.byContradiction q97)) (fun c => ?_)
  rw [wall_density]
  exact h.runs.mul (z.beats_full p c) (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := z.toSettings
                                           let q3 := Scale.v q2.G
                                           let q4 := runs z j
                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                           let q7 := Tropic.Step.one q6
                                           have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                           have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                           let q11 := Tropic.Step.two q6
                                           let q12 := x / HPrime.log p
                                           have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q14 := Tropic.Op.inv q6 2
                                           let q15 := Tropic.Op.inv q6 (HPrime.log p)
                                           let q16 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q4) (Tropic.fork q6 2 (fun h => q4 - q12) fun h =>
                                                                              q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Op.sub q6 x q2.bar) fun h => q2.bar) (Tropic.fork q6 6 (fun h => x) fun h => q14))) (Tropic.fork q6 11
                                             (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => 1 / 2) fun h => Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) (Tropic.fork q6 10 (fun h => HPrime.log p) fun h => q15)) (Tropic.fork q6 13
                                             (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h => Tropic.Step.cost q6 q3))) }
                                           have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 2 (q4 - q12) 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 3 q12 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q4 19 rfl rfl)
                                             (Tropic.Op.subRow q6 q4 q12)
                                           have q18 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q17)
                                           have q20 := Tropic.spot_intro q6 q16 10 (HPrime.log p) 19 rfl rfl
                                           have q22 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q7 2) (Tropic.Op.oneRow q6)
                                           have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q16 8 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 7 q14 19 rfl rfl) _ _ q22
                                           have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 9 _ 19 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro q6 q16 8 (1 / 2) 19 rfl rfl)
                                             (@Tropic.Op.subRow q6 _ _))
                                           have q25 := Tropic.spot_intro q6 q16 9 (Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) 19 rfl rfl
                                           have q26 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q6 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                           have q29 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                           have q31 := fun (q21 : ¬Tropic.Promo q6 true q14 (HPrime.log p)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))
                                             (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q25 q26) :); have q28 := (Tropic.Lin.plus _ _ _ _ _
                                             (Tropic.Lin.ofZero _ _ true q14 _ q24) _ q27 :); (Tropic.Lin.finish q6 q16 true q14 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q6 q16 7 q14 19 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 19 7)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) q28 0 (@Tropic.checked q6 q16 _ 19 rfl rfl)
                                                                                                 (Tropic.Op.scalePos _ _ _ _ q29) :)
                                           have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                           have q35 := fun (q33 : Tropic.Good q6 false false q14) => Tropic.Op.scalePos _ _ _ _ q29 (Tropic.Step.of_zero _ _ true q33)
                                           have q36 := Tropic.Mag.ofInv _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q16 11 q15 19 rfl rfl) rfl (Tropic.Step.cmp_link _ q11 _ _ q32 q35)
                                           let q37 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 (Scale.v q2.r)) (Scale.v q2.h)
                                           have q38 := Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q36)
                                           have q43 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q37 _ _ (@Tropic.Mag.rootMark q6 q37))
                                           have q44 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 5 q2.bar 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                             (Tropic.Step.cmp_z _ _ _ _ q8) q43
                                           have q48 := Tropic.spot_intro q6 q16 4 (Tropic.Op.sub q6 x q2.bar) 19 rfl rfl
                                           have q49 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 x q2.bar)) (Tropic.Op.leSub q6 x q2.bar) (And.right hx)
                                           have q64 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q16 7 q14 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) _ _ q29
                                           have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q16 _ q23 2) _ (@Tropic.Lin.rzTimes q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ q25 _ _ q20 _ _ (Tropic.spot_intro q6 q16 8 (1 / 2) 19 rfl rfl)
                                             (@Tropic.Op.subRow q6 _ _)) 2)
                                           have q66 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q64 _ q65)
                                           have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (@Tropic.Lin.ofGood q6 q16 _ q7 _ _ _ q25 q26) 2
                                           have q71 := fun (q63 : ¬Tropic.Cmp q6 q11 q7 (HPrime.log p)) => have q67 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))
                                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q63) 2 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ q66 _ (Tropic.Lin.plus _ _ _ _ _ q67 _ q68) :);
                                             (Tropic.Lin.finish q6 q16 true q7 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 19 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 19 10))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) 2))) q69 0 (@Tropic.checked q6 q16 _ 19 rfl rfl) (Tropic.Step.pos_one q6) :)
                                           have q72 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) _ _ q20 (Classical.byContradiction q71) q9 (Tropic.Mag.twoMark q6 q37)
                                           have q75 := Tropic.spot_intro q6 q16 12 (Scale.v q2.h) 19 rfl rfl
                                           have q76 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl)
                                           have q77 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q16 13 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 q37 _ _ (@Tropic.Mag.rootMark q6 q37))
                                           have q78 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                           have q79 := Tropic.Mag.weak _ _ _ q11 _ _ q75 _ _ (@Tropic.spot_intro q6 q16 13 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q78) (Tropic.Mag.twoMark q6 q37)
                                           have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q76) _ (Tropic.Mag.plus _ _ _ _ q77 _ q79)
                                           have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) _ _ q75 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q9 _ q80
                                             (@Tropic.checked q6 q16 _ 19 rfl rfl)
                                           have q82 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q37 _ _ (@Tropic.Mag.rootMark q6 q37))
                                           have q83 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q16 15 _ 19 rfl rfl) q82
                                           have q84 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                           have q85 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q16 14 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 15 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q84)
                                             (Tropic.Mag.twoMark q6 q37)
                                           have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q76) _ (Tropic.Mag.plus _ _ _ _ q83 _ q85)
                                           have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 14 q3 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                             (@Settings.on_h q2))) q9 _ q86 (@Tropic.checked q6 q16 _ 19 rfl rfl)
                                           have q96 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q7 (q4 - q12)) (@Iff.refl _) (Digits.runs h)
                                           have q99 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 19 1)))))) 19 rfl rfl
                                           have q101 := fun (q1 : ¬Grow q3 q4 1) => have q89 := (fun (q19 : Tropic.Cmp q6 q11 q4 q12) => have q39 := (Tropic.Step.cmp_link _ _ _ _ q19 (Tropic.Step.cmp_z q6 q3 q4 q7 q1) :);
                                             have q40 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q16 6 x 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 11 q15 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 3 q12 19 rfl rfl)
                                             (Tropic.Op.divRow q6 x (HPrime.log p)) q39 :); have q41 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.ofUnit _ _ q37 _ q40) :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _
                                             (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl))) _ q41 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q4 19 rfl rfl) _ _
                                             (Tropic.spot_intro q6 q16 3 q12 19 rfl rfl) q19 (Tropic.Step.cmp_z q6 q3 q4 q7 q1) (Tropic.Mag.twoMark q6 q37) :); have q55 := (fun (q52 : Tropic.Good q6 true true x) =>
                                             have q53 := (Tropic.Step.prod_left q6 x q15 q12 (Tropic.Op.divRow q6 x (HPrime.log p)) (Tropic.Step.sign_zero q6 x (And.left hx) q52) :); (Tropic.Step.cmp_link _ _ _ _ q19
                                             (Tropic.Step.cmp_z q6 q3 q4 q7 q1) q53 :) :); have q57 := (fun (q46 : ¬Tropic.Cmp q6 q11 x q2.bar) => have q47 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                             (Tropic.spot_intro q6 q16 5 q2.bar 19 rfl rfl) q46 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q47 (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 19 4))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q48 q49) :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ x _ (@Tropic.Lin.radd q6 q16 _ _
                                             (@Tropic.spot_intro q6 q16 4 _ 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 5 q2.bar 19 rfl rfl) x _ (Tropic.spot_intro q6 q16 6 x 19 rfl rfl) (@Tropic.Op.subRow q6 x _))) _ q50 :);
                                             (Tropic.Lin.finish q6 q16 true x true (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q6 q16 6 x 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 19 4))))) q51 0 (@Tropic.checked q6 q16 _ 19 rfl rfl) q55 :) :); have q61 := (fun (q58 : Tropic.Good q6 false false x) =>
                                             have q59 := (Tropic.Step.prod_left q6 x q15 q12 (Tropic.Op.divRow q6 x (HPrime.log p)) q58 :); (Tropic.Step.cmp_link _ _ _ _ q19 (Tropic.Step.cmp_z q6 q3 q4 q7 q1) q59 :) :);
                                             have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 6 x 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 5 q2.bar 19 rfl rfl) (Classical.byContradiction q57) q61
                                             (Tropic.Mag.twoMark q6 q37) :); have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q45) _ (Tropic.Mag.plus _ _ _ _ q62 _ q72) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q4 19 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q42 _ q73) (@Tropic.checked q6 q16 _ 19 rfl rfl) :);
                                             have q88 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q81) q87 :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                             (Tropic.spot_intro q6 q16 3 q12 19 rfl rfl) q89 :); have q94 := (fun (q10 : ¬Tropic.Cmp q6 q11 q4 (q4 - q12)) => have q91 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 2
                                             (q4 - q12) 19 rfl rfl) q10 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q90 (Tropic.Pack.spot (Nat.pow 19 2)) q91 :); (Tropic.Lin.finish q6 q16 false q4 false
                                             (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q6 _ 1 q4 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                                             (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))))
                                             (Tropic.Lin.plus _ _ _ _ _ q18 _ q92) 0 (@Tropic.checked q6 q16 _ 19 rfl rfl) (Tropic.Step.cmp_z q6 q3 q4 q7 q1) :) :); have q95 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94)
                                             (Tropic.Step.cmp_z q6 q3 q4 q7 q1) :); have q97 := (Tropic.Mag.strong _ _ q3 _ _ _ (Tropic.spot_intro q6 q16 2 (q4 - q12) 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) q96 q95 :);
                                             have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 (q4 - q12) 19 rfl rfl) (Classical.byContradiction q94)
                                             (Tropic.Step.cmp_z q6 q3 q4 q7 q1) (Tropic.Mag.twoMark q6 q3) :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) _ _
                                             (Tropic.spot_intro q6 q16 1 q4 19 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q97 _ q98) q99 :); (Tropic.Mag.finish _ _ q100 :)
                                           exact Classical.byContradiction q101)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                       rename_i qi1
                                                                                       let q2 := z.toSettings
                                                                                       let q3 := Scale.v q2.G
                                                                                       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                                                       let q5 := Cell.height c (ieval (rhythm z 8) c)
                                                                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                       let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                       let q8 := Tropic.Step.one q7
                                                                                       have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                                       have q10 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q8 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                       have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                       let q12 := q5 - 2 * q2.bar
                                                                                       have q13 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q8 q12) (@Iff.refl _) (@beats_full qi1 z p c)
                                                                                       have q15 := Tropic.Op.scaleMul q7 2 q2.bar (2 * q2.bar) 1 2 rfl (Tropic.Op.castRow q7 2)
                                                                                       have q16 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2
                                                                                                                             (fun h => q12) fun h => 2 * q2.bar)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2.bar) fun h => Scale.v q2.h)
                                                                                         (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 7 (fun h => q3) fun h => Tropic.Step.cost q7 q3))) }) 3
                                                                                         (2 * q2.bar) 11 rfl rfl
                                                                                       have q17 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2
                                                                                                                             (fun h => q12) fun h => 2 * q2.bar)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2.bar) fun h => Scale.v q2.h)
                                                                                         (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 7 (fun h => q3) fun h =>
                                                                                         Tropic.Step.cost q7 q3))) }) 4 q2.bar 11 rfl rfl
                                                                                       have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q16 _ _ q17 _ _ q15)
                                                                                       have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.radd q7 _ q12 _ (@Tropic.spot_intro q7 _ 2 q12 11 rfl rfl) _ _ q16 q5 _
                                                                                         (@Tropic.spot_intro q7 _ 1 q5 11 rfl rfl) (@Tropic.Op.subRow q7 q5 _))
                                                                                       let q21 := Tropic.Step.two q7
                                                                                       have q22 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2
                                                                                                                             (fun h => q12) fun h => 2 * q2.bar)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2.bar) fun h => Scale.v q2.h)
                                                                                         (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 7 (fun h => q3) fun h => Tropic.Step.cost q7 q3))) }) 0 q8 11 rfl rfl
                                                                                       have q23 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 (Scale.v q2.r)) (Scale.v q2.h))
                                                                                       have q24 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)
                                                                                       have q25 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q22 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q9) q24
                                                                                       have q28 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.r) (Scale.v q2.h) q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                                                       have q29 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2
                                                                                                                             (fun h => q12) fun h => 2 * q2.bar)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2.bar) fun h => Scale.v q2.h)
                                                                                         (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 7 (fun h => q3) fun h => Tropic.Step.cost q7 q3))) }) 5
                                                                                         (Scale.v q2.h) 11 rfl rfl
                                                                                       have q30 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2
                                                                                                                             (fun h => q12) fun h => 2 * q2.bar)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2.bar) fun h => Scale.v q2.h)
                                                                                         (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 7 (fun h => q3) fun h => Tropic.Step.cost q7 q3))) }) 6
                                                                                         (Tropic.Step.cost q7 (Scale.v q2.h)) 11 rfl rfl
                                                                                       have q31 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 (Scale.v q2.r)) (Scale.v q2.h))
                                                                                       have q32 := Tropic.Mag.weak _ _ _ q21 _ _ q29 _ _ q30 (Tropic.Step.cost_lb q7 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q28) q31
                                                                                       have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 6 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q23)) _ q32
                                                                                       have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q22)) _ q33
                                                                                       have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q7 _ 5 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                                         (@Settings.on_h q2))) q10 _ q34 (@Tropic.checked q7 _ _ 11 rfl rfl)
                                                                                       have q36 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q3 q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                                       have q37 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2
                                                                                                                             (fun h => q12) fun h => 2 * q2.bar)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2.bar) fun h => Scale.v q2.h)
                                                                                         (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 7 (fun h => q3) fun h => Tropic.Step.cost q7 q3))) }) 7 q3 11 rfl rfl
                                                                                       have q38 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2
                                                                                                                             (fun h => q12) fun h => 2 * q2.bar)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2.bar) fun h => Scale.v q2.h)
                                                                                         (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 7 (fun h => q3) fun h => Tropic.Step.cost q7 q3))) }) 8
                                                                                         (Tropic.Step.cost q7 q3) 11 rfl rfl
                                                                                       have q39 := Tropic.Mag.weak _ _ _ q21 _ _ q37 _ _ q38 (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q36) q31
                                                                                       have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q3 _ (@Tropic.spot_intro q7 _ 8 _ 11 rfl rfl) (@Tropic.Mag.leftMark q7 _ q3 _
                                                                                         (Tropic.Mag.leftMark _ _ _ _ q23))) _ q39
                                                                                       have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q22)) _ q40
                                                                                       have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q7 _ 7 q3 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                         (@Settings.on_h q2))) q10 _ q41 (@Tropic.checked q7 _ _ 11 rfl rfl)
                                                                                       have q49 := @Cell.height_nonneg qi1 z p c (ieval (rhythm z 8) c)
                                                                                       have q56 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2
                                                                                                                             (fun h => q12) fun h => 2 * q2.bar)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2.bar) fun h => Scale.v q2.h)
                                                                                         (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 7 (fun h => q3) fun h => Tropic.Step.cost q7 q3))) }) 2 q12 11 rfl rfl
                                                                                       have q59 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2
                                                                                                                             (fun h => q12) fun h => 2 * q2.bar)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2.bar) fun h => Scale.v q2.h)
                                                                                         (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 7 (fun h => q3) fun h => Tropic.Step.cost q7 q3))) }) 1 q5 11 rfl rfl
                                                                                       have q60 := Tropic.checked q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2
                                                                                                                          (fun h => q12) fun h => 2 * q2.bar)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2.bar) fun h => Scale.v q2.h)
                                                                                         (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 7 (fun h => q3) fun h => Tropic.Step.cost q7 q3))) }) (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                                                       have q62 := fun (q1 : ¬Grow q3 q5 1) => have q44 := (fun (q20 : Tropic.Cmp q7 q21 q5 q2.bar) => have q26 := (Tropic.Mag.plus _ _ _ _ q25 _
                                                                                         (@Tropic.Mag.weak q7 _ _ q21 q5 _ (@Tropic.spot_intro q7 _ 1 q5 11 rfl rfl) _ _ q17 q20 (@Tropic.Step.cmp_z q7 q3 q5 q8 q1)
                                                                                         (@Tropic.Mag.twoMark q7 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q8 11 rfl rfl) _ _
                                                                                         (@Tropic.spot_intro q7 _ 1 q5 11 rfl rfl) q1 q10 _ q26 (@Tropic.checked q7 _ _ 11 rfl rfl) :); have q43 := (Tropic.Mag.joinOut _ _ _ _
                                                                                         (Tropic.Mag.joinOut _ _ _ _ q27 q35) q42 :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                                         (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q44) 2 :); have q51 := (fun (q48 : Tropic.Good q7 true true q5) =>
                                                                                         Tropic.Step.cmp_z q7 q3 q5 q8 q1 (Tropic.Step.sign_zero q7 q5 q49 q48) :); have q53 := (fun (q14 : ¬Tropic.Promo q7 true q5 q12) =>
                                                                                         have q46 := (Tropic.Lin.plus _ _ _ _ _ q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (@Tropic.Lin.ofNotPromo q7 _ q5 _ q12 _
                                                                                         (@Tropic.spot_intro q7 _ 2 q12 11 rfl rfl) q14) :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q19) _ q46 :);
                                                                                         (Tropic.Lin.finish q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2 (fun h =>
                                                                                                                    q12) fun h => 2 * q2.bar)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q7 6
                                                                                         (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 7 (fun h => q3) fun h => Tropic.Step.cost q7 q3))) }) true q5 true (Tropic.Pack.spot
                                                                                         (Nat.pow 11 1)) (@Tropic.spot_intro q7 _ 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                         (Tropic.Pack.spot (Nat.pow 11 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus
                                                                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) q47 0
                                                                                         (@Tropic.checked q7 _ _ 11 rfl rfl) q51 :) :); have q54 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53) :);
                                                                                         have q55 := (Tropic.Step.cmp_link _ q21 _ _ q54 (Tropic.Step.cmp_z q7 q3 q5 q8 q1) :);
                                                                                         have q57 := (Tropic.Mag.strong _ _ q3 _ _ _ q56 _ _ q22 q13 q55 :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.weak q7 _ q3 q21 q5 _
                                                                                         (@Tropic.spot_intro q7 _ 1 q5 11 rfl rfl) q12 _ q56 q54 (Tropic.Step.cmp_z q7 q3 q5 q8 q1) (@Tropic.Mag.twoMark q7 q3)) :);
                                                                                         have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q59 q1 q10 _ q58 q60 :); (Tropic.Mag.finish _ _ q61 :)
                                                                                       exact Classical.byContradiction q62))

end Params
end OAI.NumberTheory.RankCircuits.Square
