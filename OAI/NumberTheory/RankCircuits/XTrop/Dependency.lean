-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.XTrop.Normal
import OAI.NumberTheory.RankCircuits.Trop.Tactic

/-!
Valuated linear dependence certificates.

If t = ∑ qᵢxᵢ with qᵢ standard rationals, then t is nonnegative when each
qᵢxᵢ is nonnegative or |xᵢ| ≪ |t|. Similarly for the conclusions "vanishes"
or "nonpositive".
-/

namespace OAI.NumberTheory.RankCircuits.Tropic.X

@[expose] public section

namespace D

open Growth Cash.Proof

attribute [local instance] NF.setup

variable (k : Kit) (signed : Bool) (t : k.K)

def Cone (minus : Bool) (x : k.K) :=
  Good k signed minus x ∨ x ≺ t

theorem zc : Cone k signed t false 0 :=
  .inl (by cases signed <;> simp [Good])

theorem plus (a b c : k.K)
    (ha : Cone k signed t false a)
    (hb : Cone k signed t false b) (h : AddOK a b c) : Cone k signed t false c := by
  unfold AddOK at h
  cases signed <;> simp only [Cone,Good,Bool.cond_false,Bool.cond_true] at * <;> (first
                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                     have q4 := Kit.strict k
                                                                                     let q5 : Kit := { K := k.K, field := k.field, order := k.order, strict := q4 }
                                                                                     let q6 := Step.two q5
                                                                                     let q7 := Op.sub q5 (a + b) c
                                                                                     let q8 : (Basis q5) := { base := 11, env := fork q5 2 (fork q5 0 (fun h => b) (fork q5 1 (fun h => t) fun h => c)) (fork q5 3 (fun h => a) (fork q5 4
                                                                                       (fun h => a + b) fun h => q7)) }
                                                                                     have q9 := Lin.radd _ _ _ _ (spot_intro q5 q8 3 a 11 rfl rfl) _ _ (spot_intro q5 q8 0 b 11 rfl rfl) _ _ (spot_intro q5 q8 4 (a + b) 11 rfl rfl)
                                                                                       (@Eq.refl k.K (a + b))
                                                                                     have q10 := Lin.radd _ _ _ _ (spot_intro q5 q8 5 q7 11 rfl rfl) _ _ (spot_intro q5 q8 2 c 11 rfl rfl) _ _ (spot_intro q5 q8 4 (a + b) 11 rfl rfl)
                                                                                       (Op.subRow q5 (a + b) c)
                                                                                     have q11 := Lin.ofZero _ _ false c _ (Lin.rzPlus _ _ _ q9 _ (Lin.rzNeg _ _ _ q10))
                                                                                     have q26 := @Iff.mp _ (Good q5 false false q7) (Op.eqSub q5 (a + b) c) h
                                                                                     have q27 := Lin.ofGood _ _ _ c _ _ _ (spot_intro q5 q8 5 q7 11 rfl rfl) q26
                                                                                     have q34 := fun (q1 : ¬(c = 0 ∨ Much 2 c t)) => have q14 := (fun (q13 : Good q5 false false c) => q1 (@Or.inl (c = 0) (Much 2 c t) q13) :);
                                                                                       have q18 := (fun (q16 : ¬Cmp q5 q6 t c) => have q17 := (@Or.inr (c = 0) (Much 2 c t) (@Iff.mpr _ _ (@Iff.refl _) q16) :); (q1 q17 :) :); have q22 := (fun
                                                                                       (q12 : Cmp q5 q6 c a) => have q15 := (@Iff.mp _ (¬Cmp q5 q6 t a) (Iff.refl (¬Grow 2 t a)) (Op.orElim _ _ ha (Step.cmp_link _ _ _ _ q12 q14)) :);
                                                                                       have q19 := (Mag.weak q5 q8 q6 q6 t (Pack.spot (Nat.pow 11 1)) (spot_intro q5 q8 1 t 11 rfl rfl) c (Pack.spot (Nat.pow 11 2))
                                                                                       (spot_intro q5 q8 2 c 11 rfl rfl) (Classical.byContradiction q18) (Step.cmp_z _ _ _ _ q15) (Mag.rootMark q5 q6) :); have q20 := (Mag.weak _ _ _ _ _ _
                                                                                       (spot_intro q5 q8 2 c 11 rfl rfl) _ _ (spot_intro q5 q8 3 a 11 rfl rfl) q12 q14 (Mag.rootMark q5 q6) :); have q21 := (Mag.forceOut _ _ _ _ _ _
                                                                                       (spot_intro q5 q8 3 a 11 rfl rfl) _ _ (spot_intro q5 q8 1 t 11 rfl rfl) q15 (Step.cmp_link _ _ _ _ q12 q14) _ (Mag.plus _ _ _ _ q19 _ q20)
                                                                                       (@checked q5 q8 _ 11 rfl rfl) :); (Mag.finish _ _ q21 :) :); have q23 := (Lin.ofSmall _ _ false _ true _ _ (spot_intro q5 q8 3 a 11 rfl rfl) q22 :);
                                                                                       have q24 := (Lin.plus _ _ _ _ _ q11 (Pack.swap (Pack.spot (Nat.pow 11 3))) q23 :); have q30 := (fun (q3 : ¬Cmp q5 q6 c b) =>
                                                                                       have q25 := (Lin.ofSmall _ _ false _ true _ _ (spot_intro q5 q8 0 b 11 rfl rfl) q3 :); have q28 := (Lin.plus q5 q8 false c (Pack.swap (Pack.spot
                                                                                       (Nat.pow 11 0))) q25 (Pack.spot (Nat.pow 11 5)) q27 :); (Lin.finish q5 q8 false c true (Pack.spot (Nat.pow 11 2)) (@spot_intro q5 _ 2 c 11 rfl rfl)
                                                                                       (Pack.plus (Pack.plus (Pack.plus (Pack.plus (Pack.plus (Pack.spot (Nat.pow 11 3)) (Pack.spot (Nat.pow 11 0))) (Pack.swap (Pack.spot (Nat.pow 11 4))))
                                                                                       (Pack.swap (Pack.plus (Pack.plus (Pack.spot (Nat.pow 11 5)) (Pack.spot (Nat.pow 11 2))) (Pack.swap (Pack.spot (Nat.pow 11 4)))))) (Pack.swap (Pack.spot
                                                                                       (Nat.pow 11 3)))) (Pack.plus (Pack.swap (Pack.spot (Nat.pow 11 0))) (Pack.spot (Nat.pow 11 5)))) (Lin.plus _ _ _ _ _ q24 _ q28) 0
                                                                                       (@checked q5 q8 _ 11 rfl rfl) q14 :) :); have q31 := (Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q14 :); have q32 := (@Iff.mp _
                                                                                       (¬Cmp q5 q6 t b) (Iff.refl (¬Grow 2 t b)) (Op.orElim _ _ hb q31) :); have q33 := (Mag.forceOut _ _ _ _ _ _ (@spot_intro _ _ 0 b 11 rfl rfl) _ _
                                                                                       (@spot_intro _ _ 1 t 11 rfl rfl) q32 q31 _ (@Mag.plus q5 q8 q6 _ (@Mag.weak q5 q8 q6 q6 t _ (spot_intro q5 q8 1 t 11 rfl rfl) c _
                                                                                       (spot_intro q5 q8 2 c 11 rfl rfl) (Classical.byContradiction q18) (@Step.cmp_z q5 q6 t b q32) (Mag.rootMark q5 q6)) _ (@Mag.weak q5 q8 q6 q6 c _
                                                                                       (spot_intro q5 q8 2 c 11 rfl rfl) b _ (spot_intro q5 q8 0 b 11 rfl rfl) (Classical.byContradiction q30) q14 (Mag.rootMark q5 q6)))
                                                                                       (@checked q5 q8 _ 11 rfl rfl) :); (Mag.finish _ _ q33 :)
                                                                                     exact Classical.byContradiction q34)
                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                     have q4 := Kit.strict k
                                                                                     let q5 : Kit := { K := k.K, field := k.field, order := k.order, strict := q4 }
                                                                                     let q6 : (Basis q5) := { base := 11, env := fork q5 2 (fork q5 0 (fun h => b) (fork q5 1 (fun h => t) fun h => c)) (fork q5 3 (fun h => a) (fork q5 4
                                                                                       (fun h => a + b) fun h => Op.sub q5 (a + b) c)) }
                                                                                     have q7 := Lin.radd _ _ _ _ (spot_intro q5 q6 3 a 11 rfl rfl) _ _ (spot_intro q5 q6 0 b 11 rfl rfl) _ _ (spot_intro q5 q6 4 (a + b) 11 rfl rfl)
                                                                                       (@Eq.refl k.K (a + b))
                                                                                     have q8 := spot_intro q5 q6 5 (Op.sub q5 (a + b) c) 11 rfl rfl
                                                                                     have q9 := Lin.radd _ _ _ _ q8 _ _ (spot_intro q5 q6 2 c 11 rfl rfl) _ _ (spot_intro q5 q6 4 (a + b) 11 rfl rfl) (Op.subRow q5 (a + b) c)
                                                                                     have q10 := Lin.ofZero _ _ true c _ (Lin.rzPlus _ _ _ (Lin.rzNeg _ _ _ q7) _ q9)
                                                                                     let q15 := Step.two q5
                                                                                     have q24 := checked q5 q6 (Pack.plus (Pack.plus (Pack.spot (Nat.pow 11 1)) (Pack.swap (Pack.spot (Nat.pow 11 3)))) (Pack.plus (Pack.plus (Pack.spot
                                                                                       (Nat.pow 11 2)) (Pack.swap (Pack.spot (Nat.pow 11 1)))) (Pack.plus (Pack.spot (Nat.pow 11 3)) (Pack.swap (Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                                                     have q30 := Step.of_zero _ _ true (@Iff.mp _ _ (@Op.eqSub q5 _ c) h)
                                                                                     have q31 := Lin.ofGood q5 q6 true c true (Op.sub q5 (a + b) c) (Pack.spot (Nat.pow 11 5)) q8 q30
                                                                                     have q41 := fun (q1 : ¬(0 ≤ c ∨ Much 2 c t)) => have q14 := (fun (q12 : Good q5 false false c) => have q13 := (@Or.inl (0 ≤ c) (Much 2 c t)
                                                                                       (Step.of_zero _ _ false q12) :); (q1 q13 :) :); have q19 := (fun (q17 : ¬Cmp q5 q15 t c) => have q18 := (@Or.inr (0 ≤ c) (Much 2 c t) (@Iff.mpr _ _
                                                                                       (@Iff.refl _) q17) :); (q1 q18 :) :); have q26 := (fun (q11 : Promo q5 false c a) => have q16 := (Step.cmp_link _ q15 _ _
                                                                                       (Step.promo_cmp _ _ _ _ q11) q14 :); have q20 := (Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@Op.orElim _ _ ha (@Step.promo_sign q5 c a _ q11))) :);
                                                                                       have q21 := (Mag.weak q5 q6 q15 q15 t (Pack.spot (Nat.pow 11 1)) (spot_intro q5 q6 1 t 11 rfl rfl) c (Pack.spot (Nat.pow 11 2))
                                                                                       (spot_intro q5 q6 2 c 11 rfl rfl) (Classical.byContradiction q19) q20 (Mag.rootMark q5 q15) :); have q22 := (Mag.weak _ _ _ q15 _ _
                                                                                       (spot_intro q5 q6 2 c 11 rfl rfl) _ _ (spot_intro q5 q6 3 a 11 rfl rfl) (Step.promo_cmp _ _ _ _ q11) q14 (Mag.rootMark q5 q15) :); have q23 := (@Iff.mp _
                                                                                       (¬Cmp q5 q15 t a) (Iff.refl (¬Grow 2 t a)) (Op.orElim _ _ ha (Step.promo_sign _ _ _ _ q11)) :); have q25 := (Mag.forceOut _ _ _ _ _ _
                                                                                       (spot_intro q5 q6 3 a 11 rfl rfl) _ _ (spot_intro q5 q6 1 t 11 rfl rfl) q23 q16 _ (Mag.plus _ _ _ _ q21 _ q22) q24 :); (Mag.finish _ _ q25 :) :);
                                                                                       have q27 := (Lin.ofNotPromo _ _ _ _ _ _ (spot_intro q5 q6 3 a 11 rfl rfl) q26 :); have q28 := (Lin.plus _ _ _ _ _ q10 (Pack.spot (Nat.pow 11 3)) q27 :);
                                                                                       have q34 := (fun (q33 : Good q5 true false c) => q1 (@Or.inl (0 ≤ c) (Much 2 c t) q33) :); have q36 := (fun (q3 : ¬Promo q5 false c b) =>
                                                                                       have q29 := (Lin.ofNotPromo _ _ _ _ _ _ (spot_intro q5 q6 0 b 11 rfl rfl) q3 :); have q32 := (Lin.plus _ _ _ _ (Pack.spot (Nat.pow 11 0)) q29 (Pack.swap
                                                                                       (Pack.spot (Nat.pow 11 5))) q31 :); (Lin.finish q5 q6 true c false (Pack.spot (Nat.pow 11 2)) (@spot_intro q5 _ 2 c 11 rfl rfl) (Pack.plus (Pack.plus
                                                                                       (Pack.plus (Pack.swap (Pack.plus (Pack.plus (Pack.spot (Nat.pow 11 3)) (Pack.spot (Nat.pow 11 0))) (Pack.swap (Pack.spot (Nat.pow 11 4))))) (Pack.plus
                                                                                       (Pack.plus (Pack.spot (Nat.pow 11 5)) (Pack.spot (Nat.pow 11 2))) (Pack.swap (Pack.spot (Nat.pow 11 4))))) (Pack.spot (Nat.pow 11 3))) (Pack.plus
                                                                                       (Pack.spot (Nat.pow 11 0)) (Pack.swap (Pack.spot (Nat.pow 11 5))))) (Lin.plus _ _ _ _ _ q28 _ q32) 0 (@checked q5 q6 _ 11 rfl rfl) q34 :) :);
                                                                                       have q37 := (Step.promo_sign _ _ _ _ (Classical.byContradiction q36) :); have q38 := (@Iff.mp _ (¬Cmp q5 q15 t b) (Iff.refl (¬Grow 2 t b))
                                                                                       (Op.orElim _ _ hb q37) :); have q39 := (Step.promo_cmp _ _ _ _ (Classical.byContradiction q36) :); have q40 := (Mag.forceOut _ _ _ _ _ _
                                                                                       (@spot_intro _ _ 0 b 11 rfl rfl) _ _ (@spot_intro _ _ 1 t 11 rfl rfl) q38 (Step.cmp_link _ q15 _ _ q39 q14) _ (@Mag.plus q5 q6 q15 _
                                                                                       (@Mag.weak q5 q6 q15 q15 t _ (spot_intro q5 q6 1 t 11 rfl rfl) c _ (spot_intro q5 q6 2 c 11 rfl rfl) (Classical.byContradiction q19)
                                                                                       (@Step.cmp_z q5 q15 t b q38) (Mag.rootMark q5 q15)) _ (@Mag.weak q5 q6 q15 q15 c _ (spot_intro q5 q6 2 c 11 rfl rfl) b _
                                                                                       (spot_intro q5 q6 0 b 11 rfl rfl) q39 q14 (Mag.rootMark q5 q15))) (@checked q5 q6 _ 11 rfl rfl) :); (Mag.finish _ _ q40 :)
                                                                                     exact Classical.byContradiction q41))

theorem good (m : Bool) (x a : k.K) (e : x = a) (h : Good k signed m x) :
    Cone k signed t m a := .inl (e ▸ h)
theorem small (m : Bool) (x a : k.K) (e : x = a) (h : ¬ Cmp k 2 t x) :
    Cone k signed t m a := .inr (e ▸ h)

theorem lack (m : Bool) (x a : k.K) (e : x = a) (h : ¬ Promo k m t x) :
    Cone k true t m a := by
  subst a
  by_cases g : Good k true m x
  · exact .inl g
  · exact .inr (fun l => h ⟨l,g⟩)

theorem negate (x y : k.K) (hx : Cone k signed t true x) (h : AddOK x y z) :
    Cone k signed t false y := by
  unfold AddOK z at h
  cases signed <;> simp only [Cone,Good,Bool.cond_false,Bool.cond_true] at * <;> (first
                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                     have q4 := Kit.strict k
                                                                                     let q5 : Kit := { K := k.K, field := k.field, order := k.order, strict := q4 }
                                                                                     let q6 := Step.two q5
                                                                                     have q7 := spot_intro q5 ({ base := 7, env := fork q5 1 (fork q5 0 (fun h => x) fun h => t) (fork q5 2 (fun h => y) fun h => x + y) }) 0 x 7 rfl rfl
                                                                                     have q8 := spot_intro q5 ({ base := 7, env := fork q5 1 (fork q5 0 (fun h => x) fun h => t) (fork q5 2 (fun h => y) fun h => x + y) }) 2 y 7 rfl rfl
                                                                                     have q9 := spot_intro q5 ({ base := 7, env := fork q5 1 (fork q5 0 (fun h => x) fun h => t) (fork q5 2 (fun h => y) fun h => x + y) }) 3 (x + y) 7 rfl rfl
                                                                                     have q10 := Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (@Eq.refl k.K (x + y))
                                                                                     have q25 := fun (q1 : ¬(y = 0 ∨ Much 2 y t)) => have q14 := (fun (q13 : Good q5 false false y) => q1 (@Or.inl (y = 0) (Much 2 y t) q13) :);
                                                                                       have q16 := (fun (q3 : ¬Cmp q5 q6 y x) => have q11 := (Lin.plus _ _ _ _ (Pack.spot (Nat.pow 7 0)) (Lin.ofSmall _ _ false _ false _ _ q7 q3) (Pack.swap
                                                                                       (Pack.spot (Nat.pow 7 3))) (Lin.ofGood _ _ false y true _ _ q9 h) :); have q12 := (Lin.plus _ _ _ _ _ (Lin.ofZero _ _ false y _
                                                                                       (Lin.rzNeg _ _ _ q10)) _ q11 :); (Lin.finish _ _ _ _ true _ (@spot_intro q5 _ 2 y 7 rfl rfl) _ q12 0 (@checked q5 _ _ 7 rfl rfl) q14 :) :);
                                                                                       have q17 := (Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q14 :); have q18 := (@Iff.mp _ (¬Cmp q5 q6 t x) (Iff.refl (¬Grow 2 t x))
                                                                                       (Op.orElim _ _ hx q17) :); have q21 := (fun (q19 : ¬Cmp q5 q6 t y) => have q20 := (@Or.inr (y = 0) (Much 2 y t) (@Iff.mpr _ _ (@Iff.refl _) q19) :);
                                                                                       (q1 q20 :) :); have q22 := (Mag.weak _ _ _ _ _ _ (@spot_intro q5 _ 1 t 7 rfl rfl) _ _ q8 (Classical.byContradiction q21) (Step.cmp_z _ _ _ _ q18)
                                                                                       (Mag.rootMark q5 q6) :); have q23 := (Mag.plus _ _ _ _ q22 _ (@Mag.weak q5 _ q6 q6 y _ q8 x _ q7 (Classical.byContradiction q16) q14
                                                                                       (Mag.rootMark q5 q6)) :); have q24 := (Mag.forceOut _ _ _ _ _ _ (@spot_intro _ _ 0 x 7 rfl rfl) _ _ (@spot_intro _ _ 1 t 7 rfl rfl) q18 q17 _ q23
                                                                                       (@checked q5 _ _ 7 rfl rfl) :); (Mag.finish _ _ q24 :)
                                                                                     exact Classical.byContradiction q25)
                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                     have q4 := Kit.strict k
                                                                                     let q5 : Kit := { K := k.K, field := k.field, order := k.order, strict := q4 }
                                                                                     have q6 := spot_intro q5 ({ base := 7, env := fork q5 1 (fork q5 0 (fun h => x) fun h => t) (fork q5 2 (fun h => y) fun h => x + y) }) 0 x 7 rfl rfl
                                                                                     have q7 := spot_intro q5 ({ base := 7, env := fork q5 1 (fork q5 0 (fun h => x) fun h => t) (fork q5 2 (fun h => y) fun h => x + y) }) 2 y 7 rfl rfl
                                                                                     have q8 := spot_intro q5 ({ base := 7, env := fork q5 1 (fork q5 0 (fun h => x) fun h => t) (fork q5 2 (fun h => y) fun h => x + y) }) 3 (x + y) 7 rfl rfl
                                                                                     have q9 := Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (@Eq.refl k.K (x + y))
                                                                                     have q10 := Lin.ofGood _ _ _ y _ _ _ q8 (Step.of_zero _ _ false h)
                                                                                     let q18 := Step.two q5
                                                                                     have q30 := fun (q1 : ¬(0 ≤ y ∨ Much 2 y t)) => have q14 := (fun (q13 : Good q5 true false y) => q1 (@Or.inl (0 ≤ y) (Much 2 y t) q13) :); have q16 := (fun
                                                                                       (q3 : ¬Promo q5 true y x) => have q11 := (Lin.plus _ _ _ _ (Pack.swap (Pack.spot (Nat.pow 7 0))) (Lin.ofNotPromo _ _ _ _ _ _ q6 q3) (Pack.spot
                                                                                       (Nat.pow 7 3)) q10 :); have q12 := (Lin.plus _ _ _ _ _ (Lin.ofZero _ _ true y _ q9) _ q11 :); (Lin.finish q5
                                                                                       ({ base := 7, env := fork q5 1 (fork q5 0 (fun h => x) fun h => t) (fork q5 2 (fun h => y) fun h => x + y) }) true y false (Pack.spot (Nat.pow 7 2))
                                                                                       (@spot_intro q5 _ 2 y 7 rfl rfl) (Pack.plus (Pack.plus (Pack.plus (Pack.spot (Nat.pow 7 0)) (Pack.spot (Nat.pow 7 2))) (Pack.swap (Pack.spot
                                                                                       (Nat.pow 7 3)))) (Pack.plus (Pack.swap (Pack.spot (Nat.pow 7 0))) (Pack.spot (Nat.pow 7 3)))) q12 0 (@checked q5 _ _ 7 rfl rfl) q14 :) :);
                                                                                       have q17 := (Step.promo_sign _ _ _ _ (Classical.byContradiction q16) :); have q19 := (@Iff.mp _ (¬Cmp q5 q18 t x) (Iff.refl (¬Grow 2 t x))
                                                                                       (Op.orElim _ _ hx q17) :); have q20 := (Step.promo_cmp _ _ _ _ (Classical.byContradiction q16) :); have q23 := (fun (q21 : Good q5 false false y) =>
                                                                                       have q22 := (@Or.inl (0 ≤ y) (Much 2 y t) (Step.of_zero _ _ false q21) :); (q1 q22 :) :); have q26 := (fun (q24 : ¬Cmp q5 q18 t y) =>
                                                                                       have q25 := (@Or.inr (0 ≤ y) (Much 2 y t) (@Iff.mpr _ _ (@Iff.refl _) q24) :); (q1 q25 :) :); have q27 := (Mag.weak _ _ _ _ _ _
                                                                                       (@spot_intro q5 _ 1 t 7 rfl rfl) _ _ q7 (Classical.byContradiction q26) (Step.cmp_z _ _ _ _ q19) (Mag.rootMark q5 q18) :);
                                                                                       have q28 := (Mag.plus _ _ _ _ q27 _ (@Mag.weak q5 _ q18 q18 y _ q7 x _ q6 q20 q23 (Mag.rootMark q5 q18)) :); have q29 := (Mag.forceOut _ _ _ _ _ _
                                                                                       (@spot_intro _ _ 0 x 7 rfl rfl) _ _ (@spot_intro _ _ 1 t 7 rfl rfl) q19 (Step.cmp_link _ q18 _ _ q20 q23) _ q28 (@checked q5 _ _ 7 rfl rfl) :);
                                                                                       (Mag.finish _ _ q29 :)
                                                                                     exact Classical.byContradiction q30))

private theorem nCast (n : Nat) : (n:k.K) ≼ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero]; (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 have q3 := Kit.strict k
                                 let q4 : Kit := { K := k.K, field := k.field, order := k.order, strict := q3 }
                                 have q6 := fun (q1 : @Not (@Grow k.K _ _ 2 0 1)) => Step.cmp_z _ (Step.two q4) (Step.zero q4) (Step.one q4) q1 rfl
                                 exact Classical.byContradiction q6)
  | succ n ih => rw [Nat.cast_succ]; (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q4 := Kit.strict k
                                      let q5 : Kit := { K := k.K, field := k.field, order := k.order, strict := q4 }
                                      let q6 := Step.one q5
                                      have q7 := fun (q3 : Good q5 false false q6) => Step.pos_one _ (Step.of_zero _ _ true q3)
                                      let q9 := Step.two q5
                                      have q10 := spot_intro q5 ({ base := 7, env := fork q5 0 (fun h => q6) (fork q5 1 (fun h => Nat.cast n + 1) fun h => Nat.cast n) }) 2 (Nat.cast n) 7 rfl rfl
                                      have q11 := spot_intro q5 ({ base := 7, env := fork q5 0 (fun h => q6) (fork q5 1 (fun h => Nat.cast n + 1) fun h => Nat.cast n) }) 0 q6 7 rfl rfl
                                      have q12 := spot_intro q5 ({ base := 7, env := fork q5 0 (fun h => q6) (fork q5 1 (fun h => Nat.cast n + 1) fun h => Nat.cast n) }) 1 (Nat.cast n + 1) 7 rfl rfl
                                      have q13 := Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (@Eq.refl k.K (Nat.cast n + 1))
                                      have q14 := Lin.ofZero _ _ false (Nat.cast n + 1) _ (Lin.rzNeg _ _ _ q13)
                                      have q21 := checked q5 ({ base := 7, env := fork q5 0 (fun h => q6) (fork q5 1 (fun h => Nat.cast n + 1) fun h => Nat.cast n) }) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 7 1)) (Pack.swap (Pack.spot
                                        (Nat.pow 7 0)))) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 7 0)) (Pack.swap (Pack.spot (Nat.pow 7 2)))) (Pack.plus (Pack.spot (Nat.pow 7 2)) (Pack.swap (Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                      have q23 := fun (q1 : @Not (@Grow k.K _ _ 2 (Nat.cast n + 1) 1)) => have q17 := (fun (q8 : ¬Cmp q5 q9 (Nat.cast n + 1) (Nat.cast n)) => have q15 := (Lin.plus _ _ _ _ (Pack.spot (Nat.pow 7 0))
                                        (Lin.ofSmall _ _ false _ false _ _ q11 q1) (Pack.spot (Nat.pow 7 2)) (Lin.ofSmall _ _ false _ false _ _ q10 q8) :); (Lin.finish _ _ _ _ false _ (@spot_intro q5 _ 1 _ 7 rfl rfl) _
                                        (Lin.plus _ _ _ _ _ q14 _ q15) 0 (@checked q5 _ _ 7 rfl rfl) (Step.cmp_z _ q9 _ q6 q1) :) :); have q18 := (Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Step.cmp_z _ q9 _ q6 q1) :);
                                        have q19 := (Mag.weak _ _ _ q9 _ _ q10 _ _ q11 ih q18 (Mag.rootMark q5 q9) :); have q20 := (Mag.plus _ _ _ _ q19 _ (@Mag.weak q5 _ q9 q9 _ _ q12 _ _ q10 (Classical.byContradiction q17)
                                        (Step.cmp_z _ q9 _ q6 q1) (Mag.rootMark q5 q9)) :); have q22 := (Mag.forceOut _ _ _ q9 _ _ q11 _ _ q12 q1 q7 _ q20 q21 :); (Mag.finish _ _ q22 :)
                                      exact Classical.byContradiction q23)

private theorem coef (i j : Nat) :
    0 ≤ (i:k.K)/((j:k.K)+1) ∧ (i:k.K)/((j:k.K)+1) ≼ 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : k.K := Nat.cast j + 1
   let q3 := Nat.cast i / q2
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q6 := Kit.strict k
   let q7 : Kit := { K := k.K, field := k.field, order := k.order, strict := q6 }
   let q8 := Step.two q7
   let q9 := Step.one q7
   have q10 := @Nat.cast_nonneg _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q6) i
   let q13 : (Basis q7) := { base := 13, env := fork q7 2 (fork q7 0 (fun h => q9) (fork q7 1 (fun h => q3) fun h => q2)) (fork q7 3 (fun h => Op.inv q7 q2) (fork q7 4 (fun h => Nat.cast i) fun h => Nat.cast j)) }
   have q14 := Lin.radd _ _ _ _ (spot_intro q7 q13 5 (Nat.cast j) 13 rfl rfl) _ _ (spot_intro q7 q13 0 q9 13 rfl rfl) _ _ (spot_intro q7 q13 2 q2 13 rfl rfl) (@Eq.refl k.K q2)
   have q15 := @Nat.cast_nonneg _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q6) j
   have q16 := Lin.ofGood _ _ true q9 false _ _ (spot_intro q7 q13 5 (Nat.cast j) 13 rfl rfl) q15
   have q21 := fun (q12 : ¬Promo q7 true q9 q2) => have q17 := (Lin.ofNotPromo _ _ _ _ _ _ (spot_intro q7 q13 2 q2 13 rfl rfl) q12 :); have q18 := (Lin.plus q7 q13 true q9 (Pack.spot (Nat.pow 13 5)) q16 (Pack.swap (Pack.spot
     (Nat.pow 13 2))) q17 :); have q19 := (Lin.plus q7 q13 true q9 (Pack.swap (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 5)) (Pack.spot (Nat.pow 13 0))) (Pack.swap (Pack.spot (Nat.pow 13 2))))) (Lin.ofZero _ _ true q9 _
     (Lin.rzNeg _ _ _ q14)) (Pack.plus (Pack.spot (Nat.pow 13 5)) (Pack.swap (Pack.spot (Nat.pow 13 2)))) q18 :);
     (Lin.finish q7 q13 true q9 true (Pack.spot (Nat.pow 13 0)) (@spot_intro q7 _ 0 q9 13 rfl rfl) (Pack.plus (Pack.swap (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 5)) (Pack.spot (Nat.pow 13 0))) (Pack.swap (Pack.spot (Nat.pow 13 2)))))
        (Pack.plus (Pack.spot (Nat.pow 13 5)) (Pack.swap (Pack.spot (Nat.pow 13 2))))) q19 0 (@checked q7 q13 _ 13 rfl rfl) (Step.pos_one q7) :)
   have q23 := fun (q11 : ¬Good q7 true false (Op.inv q7 q2)) => Step.promo_sign _ _ _ _ (Classical.byContradiction q21) (@Iff.mp _ _ (@Step.inv_good q7 q2 _ rfl _ _) (@Step.sign_cover q7 _ q11))
   have q24 := Step.prod_sign _ _ _ _ (Op.divRow q7 (Nat.cast i) q2) false _ q10 (Classical.byContradiction q23)
   have q27 := fun (q26 : Good q7 false false q9) => Step.pos_one _ (Step.of_zero _ _ true q26)
   have q28 := Mag.ofOne _ _ _ (spot_intro q7 q13 0 q9 13 rfl rfl)
   have q29 := Step.promo_cmp _ _ _ _ (Classical.byContradiction q21)
   have q30 := Mag.ofInv _ _ _ _ (spot_intro q7 q13 2 q2 13 rfl rfl) _ _ (spot_intro q7 q13 3 (Op.inv q7 q2) 13 rfl rfl) rfl (Step.cmp_link _ q8 _ _ q29 q27)
   have q31 := Mag.plus _ _ _ _ (Mag.ofUnit _ _ q8 _ q28) _ (Mag.ofUnit _ _ q8 _ (Mag.negUnit _ _ _ q30))
   have q36 := Mag.weak _ _ _ q8 _ _ (spot_intro q7 q13 0 q9 13 rfl rfl) _ _ (spot_intro q7 q13 2 q2 13 rfl rfl) q29 q27 (Mag.rootMark q7 q8)
   have q38 := checked q7 q13 (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 1)) (Pack.swap (Pack.spot (Nat.pow 13 0)))) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 0)) (Pack.swap (Pack.plus (Pack.spot (Nat.pow 13 2)) (Pack.spot
     (Nat.pow 13 3))))) (Pack.plus (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 4)) (Pack.spot (Nat.pow 13 3))) (Pack.swap (Pack.spot (Nat.pow 13 1)))) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 0)) (Pack.swap (Pack.spot (Nat.pow 13 4))))
     (Pack.plus (Pack.spot (Nat.pow 13 2)) (Pack.swap (Pack.spot (Nat.pow 13 0)))))))) 13 rfl rfl
   have q40 := fun (q1 : ¬(0 ≤ q3 ∧ Grow 2 q3 1)) => have q25 := (fun (q5 : Cmp q7 q8 q3 q9) => q1 (@And.intro (0 ≤ q3) (Grow 2 q3 1) q24 q5) :); have q34 := (fun (q32 : Good q7 false false (Nat.cast i)) =>
     have q33 := (Step.prod_left _ _ _ _ (Op.divRow q7 (Nat.cast i) q2) q32 :); (Step.cmp_z _ _ _ _ q25 q33 :) :); have q35 := (Mag.weak _ _ _ q8 _ _ (spot_intro q7 q13 4 (Nat.cast i) 13 rfl rfl) _ _ (spot_intro q7 q13 0 q9 13 rfl rfl)
     (nCast k i) q34 (Mag.rootMark q7 q8) :); have q37 := (Mag.plus _ _ _ _ (@Mag.ofUnit q7 q13 q8 _ (@Mag.ofMul q7 q13 _ _ (@spot_intro q7 q13 4 _ 13 rfl rfl) _ _ (spot_intro q7 q13 3 (Op.inv q7 q2) 13 rfl rfl) q3 _
     (@spot_intro q7 q13 1 q3 13 rfl rfl) (Op.divRow q7 (Nat.cast i) q2) (@Step.cmp_z q7 q8 q3 q9 q25))) _ (Mag.plus _ _ _ _ q35 _ q36) :); have q39 := (Mag.forceOut _ _ _ _ _ _ (spot_intro q7 q13 0 q9 13 rfl rfl) _ _
     (spot_intro q7 q13 1 q3 13 rfl rfl) q25 q27 _ (Mag.plus _ _ _ _ q31 _ q37) q38 :); (Mag.finish _ _ q39 :)
   exact Classical.byContradiction q40)

theorem scale (m : Bool) (i j : Nat) (x y : k.K)
    (hx : Cone k signed t m x)
    (h : MulOK (leaf (cond m ⟨0,i,j⟩ ⟨i,0,j⟩) eps) x y) :
    Cone k signed t false y := by
  cases signed <;> cases m <;> simp [MulOK,leaf,val,eps,neg_div,Cone,Good] at * <;>
    (first
     | (set_option backward.isDefEq.respectTransparency false in
        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q4 := Kit.strict k
        let q5 : Kit := { K := k.K, field := k.field, order := k.order, strict := q4 }
        let q7 := Step.two q5
        let q8 := Nat.cast i / (Nat.cast j + 1) * x
        let q9 := Op.sub q5 q8 y
        let q10 : (Basis q5) := { base := 13, env := fork q5 2 (fork q5 0 (fun h => x) (fork q5 1 (fun h => t) fun h => Step.one q5)) (fork q5 4 (fork q5 3 (fun h => y) fun h => Nat.cast i / (Nat.cast j + 1)) (fork q5 5 (fun h => q8)
          fun h => q9)) }
        have q11 := Lin.radd _ _ _ _ (spot_intro q5 q10 6 q9 13 rfl rfl) _ _ (spot_intro q5 q10 3 y 13 rfl rfl) _ _ (spot_intro q5 q10 5 q8 13 rfl rfl) (Op.subRow q5 q8 y)
        have q13 := @Iff.mp _ (Good q5 false false q9) (Op.eqSub q5 q8 y) h
        have q14 := Lin.ofGood _ _ _ y _ _ _ (spot_intro q5 q10 6 q9 13 rfl rfl) q13
        have q24 := Mag.ofOne q5 q10 (Pack.spot (Nat.pow 13 2)) (spot_intro q5 q10 2 (Step.one q5) 13 rfl rfl)
        have q25 := Mag.negUnit q5 q10 (Pack.spot (Nat.pow 13 2)) q24
        have q26 := Mag.ofUnit q5 q10 q7 (Pack.swap (Pack.spot (Nat.pow 13 2))) q25
        have q31 := spot_intro q5 q10 4 (Nat.cast i / (Nat.cast j + 1)) 13 rfl rfl
        have q40 := fun (q1 : ¬(y = 0 ∨ Much 2 y t)) => have q18 := (fun (q17 : Good q5 false false y) => q1 (@Or.inl (y = 0) (Much 2 y t) q17) :); have q20 := (fun (q6 : ¬Cmp q5 q7 y q8) => have q12 := (Lin.ofSmall _ _ false _ true _ _
          (spot_intro q5 q10 5 q8 13 rfl rfl) q6 :); have q15 := (Lin.plus q5 q10 false y (Pack.swap (Pack.spot (Nat.pow 13 5))) q12 (Pack.spot (Nat.pow 13 6)) q14 :); have q16 := (Lin.plus _ _ _ _ _ (Lin.ofZero _ _ false y _
          (Lin.rzNeg _ _ _ q11)) _ q15 :); (Lin.finish q5 q10 false y true (Pack.spot (Nat.pow 13 3)) (@spot_intro q5 _ 3 y 13 rfl rfl) (Pack.plus (Pack.swap (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 6)) (Pack.spot (Nat.pow 13 3)))
          (Pack.swap (Pack.spot (Nat.pow 13 5))))) (Pack.plus (Pack.swap (Pack.spot (Nat.pow 13 5))) (Pack.spot (Nat.pow 13 6)))) q16 0 (@checked q5 q10 _ 13 rfl rfl) q18 :) :); have q22 := (fun (q3 : Good q5 false false x) =>
          Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q18 (Step.prod_right _ _ _ _ (@Eq.refl k.K q8) q3) :); have q23 := (@Iff.mp _ (¬Cmp q5 q7 t x) (Iff.refl (¬Grow 2 t x)) (Op.orElim _ _ hx q22) :); have q29 := (fun
          (q27 : ¬Cmp q5 q7 t y) => have q28 := (@Or.inr (y = 0) (Much 2 y t) (@Iff.mpr _ _ (@Iff.refl _) q27) :); (q1 q28 :) :); have q30 := (Mag.weak _ _ _ _ _ _ (spot_intro q5 q10 1 t 13 rfl rfl) _ _ (spot_intro q5 q10 3 y 13 rfl rfl)
          (Classical.byContradiction q29) (Step.cmp_z _ _ _ _ q23) (Mag.rootMark q5 q7) :); have q34 := (fun (q32 : Good q5 false false (Nat.cast i / (Nat.cast j + 1))) => Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q18
          (Step.prod_left _ _ _ _ (@Eq.refl k.K q8) q32) :); have q35 := (Mag.weak _ _ _ q7 _ _ q31 _ _ (spot_intro q5 q10 2 (Step.one q5) 13 rfl rfl) (@And.right _ _ (@coef k i j)) q34 (Mag.rootMark q5 q7) :);
          have q36 := (Mag.weak _ _ _ _ _ _ (spot_intro q5 q10 3 y 13 rfl rfl) _ _ (spot_intro q5 q10 5 q8 13 rfl rfl) (Classical.byContradiction q20) q18 (Mag.rootMark q5 q7) :); have q37 := (Mag.plus _ _ _ _ (@Mag.ofUnit q5 q10 q7 _
          (@Mag.ofMul q5 q10 _ _ q31 x _ (@spot_intro q5 q10 0 x 13 rfl rfl) q8 _ (spot_intro q5 q10 5 q8 13 rfl rfl) (@Eq.refl k.K q8) (@Step.cmp_link q5 q7 y q8 (Classical.byContradiction q20) q18))) _ q36 :);
          have q38 := (Mag.plus _ _ _ _ (Mag.plus _ _ _ _ q26 _ q30) _ (Mag.plus _ _ _ _ q35 _ q37) :); have q39 := (Mag.forceOut _ _ _ _ _ _ (@spot_intro _ _ 0 x 13 rfl rfl) _ _ (@spot_intro _ _ 1 t 13 rfl rfl) q23 q22 _ q38
          (@checked q5 q10 _ 13 rfl rfl) :); (Mag.finish _ _ q39 :)
        exact Classical.byContradiction q40)
     | (set_option backward.isDefEq.respectTransparency false in
        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q4 := Kit.strict k
        let q5 : Kit := { K := k.K, field := k.field, order := k.order, strict := q4 }
        let q7 := Step.two q5
        let q8 := Nat.cast i / (Nat.cast j + 1) * x
        let q9 := -q8
        let q10 := Op.sub q5 q9 y
        let q11 : (Basis q5) := { base := 13, env := fork q5 3 (fork q5 1 (fork q5 0 (fun h => x) fun h => t) (fork q5 2 (fun h => Step.one q5) fun h => y)) (fork q5 5 (fork q5 4 (fun h => Nat.cast i / (Nat.cast j + 1)) fun h => q8)
          (fork q5 6 (fun h => q9) (fork q5 7 (fun h => Step.zero q5) fun h => q10))) }
        have q12 := Lin.radd _ _ _ _ (spot_intro q5 q11 6 q9 13 rfl rfl) _ _ (spot_intro q5 q11 5 q8 13 rfl rfl) _ _ (spot_intro q5 q11 7 (Step.zero q5) 13 rfl rfl) (Op.negRow q5 q8)
        have q13 := Lin.radd _ _ _ _ (spot_intro q5 q11 8 q10 13 rfl rfl) _ _ (spot_intro q5 q11 3 y 13 rfl rfl) _ _ (spot_intro q5 q11 6 q9 13 rfl rfl) (Op.subRow q5 q9 y)
        have q14 := Lin.rzPlus _ _ _ (Lin.rzNeg _ _ _ q12) _ (Lin.rzNeg _ _ _ q13)
        have q15 := Lin.ofGood _ _ false y true _ _ (spot_intro q5 q11 7 (Step.zero q5) 13 rfl rfl) rfl
        have q16 := Lin.plus q5 q11 false y (Pack.plus (Pack.swap (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 6)) (Pack.spot (Nat.pow 13 5))) (Pack.swap (Pack.spot (Nat.pow 13 7))))) (Pack.swap (Pack.plus (Pack.plus (Pack.spot
          (Nat.pow 13 8)) (Pack.spot (Nat.pow 13 3))) (Pack.swap (Pack.spot (Nat.pow 13 6)))))) (Lin.ofZero _ _ false y _ q14) (Pack.swap (Pack.spot (Nat.pow 13 7))) q15
        have q18 := @Iff.mp _ (Good q5 false false q10) (Op.eqSub q5 q9 y) h
        have q19 := Lin.ofGood _ _ _ y _ _ _ (spot_intro q5 q11 8 q10 13 rfl rfl) q18
        have q28 := Mag.ofOne q5 q11 (Pack.spot (Nat.pow 13 2)) (spot_intro q5 q11 2 (Step.one q5) 13 rfl rfl)
        have q29 := Mag.negUnit q5 q11 (Pack.spot (Nat.pow 13 2)) q28
        have q30 := Mag.ofUnit q5 q11 q7 (Pack.swap (Pack.spot (Nat.pow 13 2))) q29
        have q35 := spot_intro q5 q11 4 (Nat.cast i / (Nat.cast j + 1)) 13 rfl rfl
        have q44 := fun (q1 : ¬(y = 0 ∨ Much 2 y t)) => have q22 := (fun (q21 : Good q5 false false y) => q1 (@Or.inl (y = 0) (Much 2 y t) q21) :); have q24 := (fun (q6 : ¬Cmp q5 q7 y q8) => have q17 := (Lin.ofSmall _ _ false _ false _ _
          (spot_intro q5 q11 5 q8 13 rfl rfl) q6 :); have q20 := (Lin.plus q5 q11 false y (Pack.spot (Nat.pow 13 5)) q17 (Pack.spot (Nat.pow 13 8)) q19 :); (Lin.finish q5 q11 false y true (Pack.spot (Nat.pow 13 3))
          (@spot_intro q5 _ 3 y 13 rfl rfl) (Pack.plus (Pack.plus (Pack.plus (Pack.swap (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 6)) (Pack.spot (Nat.pow 13 5))) (Pack.swap (Pack.spot (Nat.pow 13 7))))) (Pack.swap (Pack.plus (Pack.plus
          (Pack.spot (Nat.pow 13 8)) (Pack.spot (Nat.pow 13 3))) (Pack.swap (Pack.spot (Nat.pow 13 6)))))) (Pack.swap (Pack.spot (Nat.pow 13 7)))) (Pack.plus (Pack.spot (Nat.pow 13 5)) (Pack.spot (Nat.pow 13 8))))
          (Lin.plus _ _ _ _ _ q16 _ q20) 0 (@checked q5 q11 _ 13 rfl rfl) q22 :) :); have q26 := (fun (q3 : Good q5 false false x) => Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q22 (Step.prod_right _ _ _ _
          (@Eq.refl k.K q8) q3) :); have q27 := (@Iff.mp _ (¬Cmp q5 q7 t x) (Iff.refl (¬Grow 2 t x)) (Op.orElim _ _ hx q26) :); have q33 := (fun (q31 : ¬Cmp q5 q7 t y) => have q32 := (@Or.inr (y = 0) (Much 2 y t) (@Iff.mpr _ _
          (@Iff.refl _) q31) :); (q1 q32 :) :); have q34 := (Mag.weak q5 q11 q7 q7 t (Pack.spot (Nat.pow 13 1)) (spot_intro q5 q11 1 t 13 rfl rfl) y (Pack.spot (Nat.pow 13 3)) (spot_intro q5 q11 3 y 13 rfl rfl)
          (Classical.byContradiction q33) (Step.cmp_z _ _ _ _ q27) (Mag.rootMark q5 q7) :); have q38 := (fun (q36 : Good q5 false false (Nat.cast i / (Nat.cast j + 1))) => Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q22
          (Step.prod_left _ _ _ _ (@Eq.refl k.K q8) q36) :); have q39 := (Mag.weak _ _ _ q7 _ _ q35 _ _ (spot_intro q5 q11 2 (Step.one q5) 13 rfl rfl) (@And.right _ _ (@coef k i j)) q38 (Mag.rootMark q5 q7) :);
          have q40 := (Mag.weak _ _ _ _ _ _ (spot_intro q5 q11 3 y 13 rfl rfl) _ _ (spot_intro q5 q11 5 q8 13 rfl rfl) (Classical.byContradiction q24) q22 (Mag.rootMark q5 q7) :); have q41 := (Mag.plus _ _ _ _ (@Mag.ofUnit q5 q11 q7 _
          (@Mag.ofMul q5 q11 _ _ q35 x _ (@spot_intro q5 q11 0 x 13 rfl rfl) q8 _ (spot_intro q5 q11 5 q8 13 rfl rfl) (@Eq.refl k.K q8) (@Step.cmp_link q5 q7 y q8 (Classical.byContradiction q24) q22))) _ q40 :);
          have q42 := (Mag.plus _ _ _ _ (Mag.plus _ _ _ _ q30 _ q34) _ (Mag.plus _ _ _ _ q39 _ q41) :); have q43 := (Mag.forceOut _ _ _ _ _ _ (@spot_intro _ _ 0 x 13 rfl rfl) _ _ (@spot_intro _ _ 1 t 13 rfl rfl) q27 q26 _ q42
          (@checked q5 q11 _ 13 rfl rfl) :); (Mag.finish _ _ q43 :)
        exact Classical.byContradiction q44)
     | (set_option backward.isDefEq.respectTransparency false in
        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q4 := Kit.strict k
        let q5 : Kit := { K := k.K, field := k.field, order := k.order, strict := q4 }
        let q7 := Nat.cast i / (Nat.cast j + 1) * x
        let q8 : (Basis q5) := { base := 13, env := fork q5 2 (fork q5 0 (fun h => x) (fork q5 1 (fun h => t) fun h => Step.one q5)) (fork q5 4 (fork q5 3 (fun h => y) fun h => Nat.cast i / (Nat.cast j + 1)) (fork q5 5 (fun h => q7)
          fun h => Op.sub q5 q7 y)) }
        have q9 := Step.of_zero _ _ true (@Iff.mp _ _ (@Op.eqSub q5 q7 y) h)
        have q10 := Lin.ofGood _ _ _ y _ _ _ (spot_intro q5 q8 6 (Op.sub q5 q7 y) 13 rfl rfl) q9
        let q21 := Step.two q5
        have q30 := Mag.ofOne q5 q8 (Pack.spot (Nat.pow 13 2)) (spot_intro q5 q8 2 (Step.one q5) 13 rfl rfl)
        have q31 := Mag.ofUnit q5 q8 q21 (Pack.swap (Pack.spot (Nat.pow 13 2))) (Mag.negUnit q5 q8 (Pack.spot (Nat.pow 13 2)) q30)
        have q36 := spot_intro q5 q8 4 (Nat.cast i / (Nat.cast j + 1)) 13 rfl rfl
        have q45 := fun (q1 : ¬(0 ≤ y ∨ Much 2 y t)) => have q15 := (fun (q14 : Good q5 true false y) => q1 (@Or.inl (0 ≤ y) (Much 2 y t) q14) :); have q17 := (fun (q6 : ¬Promo q5 false y q7) => have q11 := (Lin.ofNotPromo q5 q8 y false q7
          (Pack.spot (Nat.pow 13 5)) (spot_intro q5 q8 5 q7 13 rfl rfl) q6 :); have q12 := (Lin.plus _ _ _ _ (Pack.spot (Nat.pow 13 5)) q11 (Pack.swap (Pack.spot (Nat.pow 13 6))) q10 :); have q13 := (Lin.plus _ _ _ _ _
          (@Lin.ofZero q5 _ _ y _ (@Lin.radd q5 _ _ _ (@spot_intro q5 _ 6 _ 13 rfl rfl) y _ (@spot_intro q5 _ 3 y 13 rfl rfl) q7 _ (@spot_intro q5 _ 5 q7 13 rfl rfl) (@Op.subRow q5 q7 y))) _ q12 :); (Lin.finish q5 q8 true y false (Pack.spot
          (Nat.pow 13 3)) (@spot_intro q5 _ 3 y 13 rfl rfl) (Pack.plus (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 6)) (Pack.spot (Nat.pow 13 3))) (Pack.swap (Pack.spot (Nat.pow 13 5)))) (Pack.plus (Pack.spot (Nat.pow 13 5)) (Pack.swap
          (Pack.spot (Nat.pow 13 6))))) q13 0 (@checked q5 q8 _ 13 rfl rfl) q15 :) :); have q20 := (fun (q3 : Good q5 true false x) => have q18 := (Step.prod_sign _ _ _ _ rfl false _ (@And.left _ _ (@coef k i j)) q3 :);
          (Step.promo_sign q5 y q7 false (Classical.byContradiction q17) q18 :) :); have q22 := (@Iff.mp _ (¬Cmp q5 q21 t x) (Iff.refl (¬Grow 2 t x)) (Op.orElim _ _ hx q20) :); have q24 := (Step.promo_cmp _ _ _ _
          (Classical.byContradiction q17) :); have q27 := (fun (q25 : Good q5 false false y) => have q26 := (@Or.inl (0 ≤ y) (Much 2 y t) (Step.of_zero _ _ false q25) :); (q1 q26 :) :); have q29 := (fun (q23 : Good q5 false false x) =>
          Step.cmp_link _ q21 _ _ q24 q27 (Step.prod_right _ _ _ _ (@Eq.refl k.K q7) q23) :); have q34 := (fun (q32 : ¬Cmp q5 q21 t y) => have q33 := (@Or.inr (0 ≤ y) (Much 2 y t) (@Iff.mpr _ _ (@Iff.refl _) q32) :); (q1 q33 :) :);
          have q35 := (Mag.weak q5 q8 q21 q21 t (Pack.spot (Nat.pow 13 1)) (spot_intro q5 q8 1 t 13 rfl rfl) y (Pack.spot (Nat.pow 13 3)) (spot_intro q5 q8 3 y 13 rfl rfl) (Classical.byContradiction q34) (Step.cmp_z _ _ _ _ q22)
          (Mag.rootMark q5 q21) :); have q39 := (fun (q37 : Good q5 false false (Nat.cast i / (Nat.cast j + 1))) => Step.cmp_link _ q21 _ _ q24 q27 (Step.prod_left _ _ _ _ (@Eq.refl k.K q7) q37) :);
          have q40 := (Mag.weak _ _ _ q21 _ _ q36 _ _ (spot_intro q5 q8 2 (Step.one q5) 13 rfl rfl) (@And.right _ _ (@coef k i j)) q39 (Mag.rootMark q5 q21) :); have q41 := (Mag.weak _ _ _ q21 _ _ (spot_intro q5 q8 3 y 13 rfl rfl) _ _
          (spot_intro q5 q8 5 q7 13 rfl rfl) q24 q27 (Mag.rootMark q5 q21) :); have q42 := (Mag.plus _ _ _ _ (@Mag.ofUnit q5 q8 q21 _ (@Mag.ofMul q5 q8 _ _ q36 x _ (@spot_intro q5 q8 0 x 13 rfl rfl) q7 _ (spot_intro q5 q8 5 q7 13 rfl rfl)
          (@Eq.refl k.K q7) (@Step.cmp_link q5 q21 y q7 q24 q27))) _ q41 :); have q43 := (Mag.plus _ _ _ _ (Mag.plus _ _ _ _ q31 _ q35) _ (Mag.plus _ _ _ _ q40 _ q42) :); have q44 := (Mag.forceOut _ _ _ _ _ _
          (@spot_intro _ _ 0 x 13 rfl rfl) _ _ (@spot_intro _ _ 1 t 13 rfl rfl) q22 q29 _ q43 (@checked q5 q8 _ 13 rfl rfl) :); (Mag.finish _ _ q44 :)
        exact Classical.byContradiction q45)
     | (set_option backward.isDefEq.respectTransparency false in
        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q4 := Kit.strict k
        let q5 : Kit := { K := k.K, field := k.field, order := k.order, strict := q4 }
        let q7 := Nat.cast i / (Nat.cast j + 1) * x
        let q8 := -q7
        let q9 := Step.zero q5
        let q10 : (Basis q5) := { base := 13, env := fork q5 3 (fork q5 1 (fork q5 0 (fun h => x) fun h => t) (fork q5 2 (fun h => Step.one q5) fun h => y)) (fork q5 5 (fork q5 4 (fun h => Nat.cast i / (Nat.cast j + 1)) fun h => q7)
          (fork q5 6 (fun h => q8) (fork q5 7 (fun h => q9) fun h => Op.sub q5 q8 y))) }
        have q11 := Lin.radd _ _ _ _ (spot_intro q5 q10 6 q8 13 rfl rfl) _ _ (spot_intro q5 q10 5 q7 13 rfl rfl) _ _ (spot_intro q5 q10 7 q9 13 rfl rfl) (Op.negRow q5 q7)
        have q12 := Lin.radd _ _ _ _ (@spot_intro q5 q10 8 _ 13 rfl rfl) _ _ (spot_intro q5 q10 3 y 13 rfl rfl) _ _ (spot_intro q5 q10 6 q8 13 rfl rfl) (Op.subRow q5 q8 y)
        have q13 := Lin.ofZero _ _ true y _ (Lin.rzPlus _ _ _ q11 _ q12)
        have q14 := Lin.ofGood _ _ _ y _ _ _ (spot_intro q5 q10 7 q9 13 rfl rfl) (Step.of_zero _ _ false (@Eq.refl k.K q9))
        have q15 := Lin.plus q5 q10 true y (Pack.plus (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 6)) (Pack.spot (Nat.pow 13 5))) (Pack.swap (Pack.spot (Nat.pow 13 7)))) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 8)) (Pack.spot
          (Nat.pow 13 3))) (Pack.swap (Pack.spot (Nat.pow 13 6))))) q13 (Pack.spot (Nat.pow 13 7)) q14
        have q17 := Step.of_zero _ _ true (@Iff.mp _ _ (@Op.eqSub q5 q8 y) h)
        have q18 := Lin.ofGood _ _ _ y _ _ _ (spot_intro q5 q10 8 (Op.sub q5 q8 y) 13 rfl rfl) q17
        let q27 := Step.two q5
        have q36 := Mag.ofOne q5 q10 (Pack.spot (Nat.pow 13 2)) (spot_intro q5 q10 2 (Step.one q5) 13 rfl rfl)
        have q37 := Mag.negUnit q5 q10 (Pack.spot (Nat.pow 13 2)) q36
        have q38 := Mag.ofUnit q5 q10 q27 (Pack.swap (Pack.spot (Nat.pow 13 2))) q37
        have q43 := spot_intro q5 q10 4 (Nat.cast i / (Nat.cast j + 1)) 13 rfl rfl
        have q52 := fun (q1 : ¬(0 ≤ y ∨ Much 2 y t)) => have q21 := (fun (q20 : Good q5 true false y) => q1 (@Or.inl (0 ≤ y) (Much 2 y t) q20) :); have q23 := (fun (q6 : ¬Promo q5 true y q7) => have q16 := (Lin.ofNotPromo _ _ _ _ _ _
          (spot_intro q5 q10 5 q7 13 rfl rfl) q6 :); have q19 := (Lin.plus _ _ _ _ (Pack.swap (Pack.spot (Nat.pow 13 5))) q16 (Pack.swap (Pack.spot (Nat.pow 13 8))) q18 :); (Lin.finish q5 q10 true y false (Pack.spot (Nat.pow 13 3))
          (@spot_intro q5 _ 3 y 13 rfl rfl) (Pack.plus (Pack.plus (Pack.plus (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 6)) (Pack.spot (Nat.pow 13 5))) (Pack.swap (Pack.spot (Nat.pow 13 7)))) (Pack.plus (Pack.plus (Pack.spot
          (Nat.pow 13 8)) (Pack.spot (Nat.pow 13 3))) (Pack.swap (Pack.spot (Nat.pow 13 6))))) (Pack.spot (Nat.pow 13 7))) (Pack.plus (Pack.swap (Pack.spot (Nat.pow 13 5))) (Pack.swap (Pack.spot (Nat.pow 13 8)))))
          (Lin.plus _ _ _ _ _ q15 _ q19) 0 (@checked q5 q10 _ 13 rfl rfl) q21 :) :); have q26 := (fun (q3 : Good q5 true true x) => have q24 := (Step.prod_sign _ _ _ _ rfl false _ (@And.left _ _ (@coef k i j)) q3 :);
          (Step.promo_sign q5 y q7 true (Classical.byContradiction q23) q24 :) :); have q28 := (@Iff.mp _ (¬Cmp q5 q27 t x) (Iff.refl (¬Grow 2 t x)) (Op.orElim _ _ hx q26) :); have q30 := (Step.promo_cmp _ _ _ _
          (Classical.byContradiction q23) :); have q33 := (fun (q31 : Good q5 false false y) => have q32 := (@Or.inl (0 ≤ y) (Much 2 y t) (Step.of_zero _ _ false q31) :); (q1 q32 :) :); have q35 := (fun (q29 : Good q5 false false x) =>
          Step.cmp_link _ q27 _ _ q30 q33 (Step.prod_right _ _ _ _ (@Eq.refl k.K q7) q29) :); have q41 := (fun (q39 : ¬Cmp q5 q27 t y) => have q40 := (@Or.inr (0 ≤ y) (Much 2 y t) (@Iff.mpr _ _ (@Iff.refl _) q39) :); (q1 q40 :) :);
          have q42 := (Mag.weak q5 q10 q27 q27 t (Pack.spot (Nat.pow 13 1)) (spot_intro q5 q10 1 t 13 rfl rfl) y (Pack.spot (Nat.pow 13 3)) (spot_intro q5 q10 3 y 13 rfl rfl) (Classical.byContradiction q41) (Step.cmp_z _ _ _ _ q28)
          (Mag.rootMark q5 q27) :); have q46 := (fun (q44 : Good q5 false false (Nat.cast i / (Nat.cast j + 1))) => Step.cmp_link _ q27 _ _ q30 q33 (Step.prod_left _ _ _ _ (@Eq.refl k.K q7) q44) :);
          have q47 := (Mag.weak _ _ _ q27 _ _ q43 _ _ (spot_intro q5 q10 2 (Step.one q5) 13 rfl rfl) (@And.right _ _ (@coef k i j)) q46 (Mag.rootMark q5 q27) :); have q48 := (Mag.weak _ _ _ q27 _ _ (spot_intro q5 q10 3 y 13 rfl rfl) _ _
          (spot_intro q5 q10 5 q7 13 rfl rfl) q30 q33 (Mag.rootMark q5 q27) :); have q49 := (Mag.plus _ _ _ _ (@Mag.ofUnit q5 q10 q27 _ (@Mag.ofMul q5 q10 _ _ q43 x _ (@spot_intro q5 q10 0 x 13 rfl rfl) q7 _
          (spot_intro q5 q10 5 q7 13 rfl rfl) (@Eq.refl k.K q7) (@Step.cmp_link q5 q27 y q7 q30 q33))) _ q48 :); have q50 := (Mag.plus _ _ _ _ (Mag.plus _ _ _ _ q38 _ q42) _ (Mag.plus _ _ _ _ q47 _ q49) :);
          have q51 := (Mag.forceOut _ _ _ _ _ _ (@spot_intro _ _ 0 x 13 rfl rfl) _ _ (@spot_intro _ _ 1 t 13 rfl rfl) q28 q35 _ q50 (@checked q5 q10 _ 13 rfl rfl) :); (Mag.finish _ _ q51 :)
        exact Classical.byContradiction q52))

theorem donePos (x : k.K)
    (hx : Cone k signed t false x)
    (eq : t = x) :
    Good k signed false t := by
  subst x
  cases signed <;> simp [Cone,Good] at * <;> (first
                                              | (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := Kit.strict k
                                                 let q3 : Kit := { K := k.K, field := k.field, order := k.order, strict := q2 }
                                                 have q4 := spot_intro q3 ({ base := 3, env := fun h => t }) 0 t 3 rfl rfl
                                                 have q5 := Mag.zero q3 ({ base := 3, env := fun h => t }) (Step.two q3)
                                                 have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 have q8 := checked q3 ({ base := 3, env := fun h => t }) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 3 0)) (Pack.swap (Pack.spot (Nat.pow 3 0)))) Pack.zero) 3 rfl rfl
                                                 have q10 := fun (q1 : ¬t = 0) => have q7 := (@Iff.mp _ (¬Cmp q3 (Step.two q3) t t) (Iff.refl (¬Grow 2 t t)) (Op.orElim _ _ hx q1) :);
                                                   (Mag.finish _ _ (Mag.forceOut _ _ _ _ _ _ q4 _ _ q4 q7 q1 _ q5 q8) :)
                                                 exact Classical.byContradiction q10)
                                              | (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := Kit.strict k
                                                 let q3 : Kit := { K := k.K, field := k.field, order := k.order, strict := q2 }
                                                 have q4 := spot_intro q3 ({ base := 3, env := fun h => t }) 0 t 3 rfl rfl
                                                 have q6 := Mag.zero q3 ({ base := 3, env := fun h => t }) (Step.two q3)
                                                 have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 have q9 := checked q3 ({ base := 3, env := fun h => t }) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 3 0)) (Pack.swap (Pack.spot (Nat.pow 3 0)))) Pack.zero) 3 rfl rfl
                                                 have q11 := fun (q1 : ¬0 ≤ t) => have q5 := (Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@Op.orElim _ _ hx q1)) :); have q8 := (@Iff.mp _ (¬Cmp q3 (Step.two q3) t t) (Iff.refl
                                                   (¬Grow 2 t t)) (Op.orElim _ _ hx q1) :); (Mag.finish _ _ (Mag.forceOut _ _ _ _ _ _ q4 _ _ q4 q8 q5 _ q6 q9) :)
                                                 exact Classical.byContradiction q11))

theorem doneNeg (x a : k.K)
    (hx : Cone k signed t false x)
    (eq : t = a) (h : AddOK x a z) :
    Good k signed true t := by
  subst a
  unfold AddOK z at h
  cases signed <;> simp [Cone,Good] at * <;> (first
                                              | (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 have q4 := Kit.strict k
                                                 let q5 : Kit := { K := k.K, field := k.field, order := k.order, strict := q4 }
                                                 let q6 := Step.two q5
                                                 have q7 := spot_intro q5 ({ base := 7, env := fork q5 0 (fun h => x) (fork q5 1 (fun h => t) fun h => x + t) }) 0 x 7 rfl rfl
                                                 have q8 := spot_intro q5 ({ base := 7, env := fork q5 0 (fun h => x) (fork q5 1 (fun h => t) fun h => x + t) }) 1 t 7 rfl rfl
                                                 have q9 := spot_intro q5 ({ base := 7, env := fork q5 0 (fun h => x) (fork q5 1 (fun h => t) fun h => x + t) }) 2 (x + t) 7 rfl rfl
                                                 have q10 := Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (@Eq.refl k.K (x + t))
                                                 have q17 := fun (q1 : ¬t = 0) => have q14 := (fun (q3 : ¬Cmp q5 q6 t x) => have q11 := (Lin.plus _ _ _ _ (Pack.spot (Nat.pow 7 0)) (Lin.ofSmall _ _ false _ false _ _ q7 q3) (Pack.swap
                                                   (Pack.spot (Nat.pow 7 2))) (Lin.ofGood _ _ false t true _ _ q9 h) :); have q12 := (Lin.plus _ _ _ _ _ (Lin.ofZero _ _ false t _ (Lin.rzNeg _ _ _ q10)) _ q11 :); (Lin.finish _ _ _ _ true _
                                                   (@spot_intro q5 _ 1 t 7 rfl rfl) _ q12 0 (@checked q5 _ _ 7 rfl rfl) q1 :) :); have q15 := (Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q1 :);
                                                   (@Iff.mp _ (¬Cmp q5 q6 t x) (Iff.refl (¬Grow 2 t x)) (Op.orElim _ _ hx q15) (Classical.byContradiction q14) :)
                                                 exact Classical.byContradiction q17)
                                              | (set_option backward.isDefEq.respectTransparency false in
                                                 have q3 := Kit.strict k
                                                 let q4 : Kit := { K := k.K, field := k.field, order := k.order, strict := q3 }
                                                 have q5 := spot_intro q4 ({ base := 7, env := fork q4 0 (fun h => x) (fork q4 1 (fun h => t) fun h => x + t) }) 0 x 7 rfl rfl
                                                 have q6 := spot_intro q4 ({ base := 7, env := fork q4 0 (fun h => x) (fork q4 1 (fun h => t) fun h => x + t) }) 1 t 7 rfl rfl
                                                 have q7 := spot_intro q4 ({ base := 7, env := fork q4 0 (fun h => x) (fork q4 1 (fun h => t) fun h => x + t) }) 2 (x + t) 7 rfl rfl
                                                 have q8 := Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (@Eq.refl k.K (x + t))
                                                 have q9 := Lin.ofGood _ _ _ t _ _ _ q7 (Step.of_zero _ _ true h)
                                                 have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 have q20 := fun (q1 : ¬t ≤ 0) => have q13 := (fun (q2 : ¬Promo q4 false t x) => have q10 := (Lin.plus _ _ _ _ (Pack.spot (Nat.pow 7 0)) (Lin.ofNotPromo _ _ _ _ _ _ q5 q2) (Pack.swap
                                                   (Pack.spot (Nat.pow 7 2))) q9 :); have q11 := (Lin.plus _ _ _ _ _ (Lin.ofZero _ _ true t _ (Lin.rzNeg _ _ _ q8)) _ q10 :); (Lin.finish _ _ _ _ true _
                                                   (@spot_intro q4 _ 1 t 7 rfl rfl) _ q11 0 (@checked q4 _ _ 7 rfl rfl) q1 :) :); have q16 := (Step.promo_cmp _ _ _ _ (Classical.byContradiction q13) :); have q18 := (fun
                                                   (q14 : ¬Good q4 true false x) => @Iff.mp _ (¬Cmp q4 (Step.two q4) t x) (Iff.refl (¬Grow 2 t x)) (Op.orElim _ _ hx q14) q16 :);
                                                   (Step.promo_sign _ _ _ _ (Classical.byContradiction q13) (Classical.byContradiction q18) :)
                                                 exact Classical.byContradiction q20))

end D
end












end OAI.NumberTheory.RankCircuits.Tropic.X
