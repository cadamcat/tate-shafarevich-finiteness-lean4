-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.SSA

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Classical
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}

variable {o : Obs G}

namespace Market

/-- Learning h adds negligible cost over g. -/
structure Knows (M : Market B) (o : Obs G) (g h : Guard s) : Prop where
  left : B.Ok g
  right : B.Ok h
  bill : o.Vanish (M.delta g h)

namespace Knows

theorem approx (p : M.Knows o g h) : o.Vanish (M.cost (g ⊔ h) - M.cost g) :=
  p.bill

theorem exactTop (p : M.Knows ⊤ g h) : M.cost (g ⊔ h) = M.cost g :=
  sub_eq_zero.mp (vanish_top.mp p.approx)

theorem free (hg : B.Ok g) (hh : B.Ok h) (l : M.cost (g ⊔ h) ≤ M.cost g) : M.Knows o g h :=
  ⟨hg,hh,by unfold delta; (set_option backward.isDefEq.respectTransparency false in
                           let q2 := Scale.R.val (M.cost (g ⊔ h))
                           let q3 := q2 - Scale.R.val (M.cost g)
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           have q6 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3) fun h => Scale.R.val (M.cost g)) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 (Scale.R.val
                             (M.cost g)) q2) }) 0 q3 9 rfl rfl
                           have q7 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3) fun h => Scale.R.val (M.cost g)) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 (Scale.R.val
                             (M.cost g)) q2) }) 1 (Scale.R.val (M.cost g)) 9 rfl rfl
                           have q8 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3) fun h => Scale.R.val (M.cost g)) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 (Scale.R.val
                             (M.cost g)) q2) }) 2 q2 9 rfl rfl
                           have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q5 q2 (Scale.R.val (M.cost g)))
                           have q10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 9 rfl rfl) _ _ q8 _ _ q7 (Tropic.Op.subRow q5 (Scale.R.val (M.cost g)) q2)
                           have q11 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                           have q12 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Scale.R.val (M.cost g)) q2)) (Tropic.Op.leSub q5 (Scale.R.val (M.cost g)) q2) (@Iff.mp _ _ (@RTrop.le G _ _) (@mono s G B M g _
                             (@Budget.Ok.sup s G B g h hg hh) (@le_sup_left _ _ g h)))
                           have q13 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3) fun h => Scale.R.val (M.cost g)) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 (Scale.R.val
                             (M.cost g)) q2) }) 3 (Tropic.Op.sub q5 (Scale.R.val (M.cost g)) q2) 9 rfl rfl
                           have q14 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q13 q12)
                           let q17 := Scale.R.val o.unit
                           have q21 := fun (q19 : Tropic.Good q5 false false q17) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q17) (¬Tropic.Good q5 true true q17) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q17) (Iff.mp
                             (@RTrop.lt G 0 o.unit) (@Obs.pos G o)) (Tropic.Step.of_zero q5 q17 true q19)
                           have q26 := fun (q1 : ¬Obs.Vanish o (M.cost (g ⊔ h) - M.cost g)) => have q18 := (fun (q16 : ¬Tropic.Cmp q5 (Scale.v o.q) q17 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q24 := (fun
                             (q15 : Tropic.Good q5 true false q3) => have q22 := (Tropic.Step.sign_zero _ _ q15 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q2 _) (@Iff.mp _ _ (@RTrop.le G _ _) l)) :); (Tropic.Step.cmp_link _ _ _ _
                             (byContradiction q18) q21 q22 :) :); (Tropic.Lin.finish q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3) fun h => Scale.R.val (M.cost g)) (Tropic.fork q5 2 (fun h => q2) fun h =>
                                                                     Tropic.Op.sub q5 (Scale.R.val (M.cost g)) q2) }) true q3 false (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) q14 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q24 :)
                           exact byContradiction q26)⟩

theorem ofTop (p : M.Knows ⊤ g h) : M.Knows o g h :=
  free p.left p.right p.exactTop.le

theorem of_le (hg : B.Ok g) (l : h ≤ g) : M.Knows o g h :=
  free hg (hg.down l) (by rw [sup_eq_left.mpr l])

theorem refl (hg : B.Ok g) : M.Knows o g g :=
  of_le hg le_rfl

theorem down (p : M.Knows o g h) (l : k ≤ h) : M.Knows o g k :=
  ⟨p.left,p.right.down l,by (set_option backward.isDefEq.respectTransparency false in
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Scale.R.val (delta M g k)
                             let q6 := Scale.R.val (delta M g h)
                             let q7 := Tropic.Op.sub q4 q5 q6
                             have q8 := @Iff.mp _ (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q6) (@Iff.mp _ _ (@RTrop.le G _ _) (@delta_mono s G B M g h k (@left s G B M o g h p) (@right s G B M o g h p) l))
                             let q9 := Scale.R.val o.unit
                             let q10 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q9) (Tropic.fork q4 2 (fun h => q5) fun h => q7) }
                             have q11 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q10 3 q7 7 rfl rfl) q8
                             have q20 := fun (q18 : Tropic.Good q4 false false q9) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q9) (Iff.mp
                               (@RTrop.lt G 0 o.unit) (@Obs.pos G o)) (Tropic.Step.of_zero q4 q9 true q18)
                             have q21 := @Iff.mp _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (delta M g k)) (nonneg M (left p) (Budget.Ok.down (right p) l))
                             have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v o.q) q9 q6) (@Iff.refl _) (bill p)
                             have q32 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                             have q34 := fun (q1 : ¬Obs.Vanish o (delta M g k)) => have q17 := (fun (q16 : ¬Tropic.Cmp q4 (Scale.v o.q) q9 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q23 := (fun
                               (q15 : Tropic.Good q4 true true q5) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q17) q20 (Tropic.Step.sign_zero _ _ q21 q15) :); have q25 := (fun (q2 : ¬Tropic.Promo q4 true q5 q6) =>
                               have q12 := (Tropic.Lin.ofNotPromo q4 q10 q5 true q6 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q4 q10 0 q6 7 rfl rfl) q2 :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 0))) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q11 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q5 _ (@Tropic.Lin.radd q4 _ _ _
                               (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q4 _ 0 q6 7 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) (@Tropic.Op.subRow q4 q5 q6))) _ q13 :);
                               (Tropic.Lin.finish q4 q10 true q5 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                               (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 3))))) q14 0 (@Tropic.checked q4 q10 _ 7 rfl rfl) q23 :) :); have q26 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q25) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
                               (byContradiction q17) q20 :); have q28 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q26 q27 :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 1 q9 7 rfl rfl) _ _
                               (Tropic.spot_intro q4 q10 2 q5 7 rfl rfl) (byContradiction q17) q20 (Tropic.Mag.rootMark q4 (Scale.v o.q)) :); have q31 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _
                               (Tropic.spot_intro q4 q10 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 q6 7 rfl rfl) q26 q27 (Tropic.Mag.twoMark q4 (Scale.v o.q)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q4 q10 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q9 7 rfl rfl) q29 q28 _ (Tropic.Mag.plus _ _ _ _ q30 _ q31) q32 :); (Tropic.Mag.finish _ _ q33 :)
                             exact byContradiction q34)⟩

theorem fst (p : M.Knows o g (h ⊔ k)) : M.Knows o g h := p.down le_sup_left
theorem snd (p : M.Knows o g (h ⊔ k)) : M.Knows o g k := p.down le_sup_right

theorem up (p : M.Knows o g h) (hk : B.Ok k) (l : g ≤ k) : M.Knows o k h :=
  ⟨hk,p.right,by (set_option backward.isDefEq.respectTransparency false in
                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                  let q5 := Scale.R.val (delta M k h)
                  let q6 := Scale.R.val (delta M g h)
                  let q7 := Tropic.Op.sub q4 q5 q6
                  have q8 := @Iff.mp _ (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q6) (@Iff.mp _ _ (@RTrop.le G _ _) (@shrink s G B M k h g hk (@right s G B M o g h p) l))
                  let q9 := Scale.R.val o.unit
                  let q10 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q9) (Tropic.fork q4 2 (fun h => q5) fun h => q7) }
                  have q11 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q10 3 q7 7 rfl rfl) q8
                  have q20 := fun (q18 : Tropic.Good q4 false false q9) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q9) (Iff.mp
                    (@RTrop.lt G 0 o.unit) (@Obs.pos G o)) (Tropic.Step.of_zero q4 q9 true q18)
                  have q21 := @Iff.mp _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (delta M k h)) (nonneg M hk (right p))
                  have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v o.q) q9 q6) (@Iff.refl _) (bill p)
                  have q32 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                  have q34 := fun (q1 : ¬Obs.Vanish o (delta M k h)) => have q17 := (fun (q16 : ¬Tropic.Cmp q4 (Scale.v o.q) q9 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q23 := (fun (q15 : Tropic.Good q4 true true q5) =>
                    Tropic.Step.cmp_link _ _ _ _ (byContradiction q17) q20 (Tropic.Step.sign_zero _ _ q21 q15) :); have q25 := (fun (q2 : ¬Tropic.Promo q4 true q5 q6) => have q12 := (Tropic.Lin.ofNotPromo q4 q10 q5 true q6 (Tropic.Pack.spot
                    (Nat.pow 7 0)) (Tropic.spot_intro q4 q10 0 q6 7 rfl rfl) q2 :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q11 :);
                    have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q5 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q4 _ 0 q6 7 rfl rfl) q5 _
                    (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) (@Tropic.Op.subRow q4 q5 q6))) _ q13 :); (Tropic.Lin.finish q4 q10 true q5 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q14 0 (@Tropic.checked q4 q10 _ 7 rfl rfl) q23 :) :); have q26 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q25) :);
                    have q27 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q17) q20 :); have q28 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q26 q27 :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q4 q10 1 q9 7 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q5 7 rfl rfl) (byContradiction q17) q20 (Tropic.Mag.rootMark q4 (Scale.v o.q)) :); have q31 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _
                    (Tropic.spot_intro q4 q10 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 q6 7 rfl rfl) q26 q27 (Tropic.Mag.twoMark q4 (Scale.v o.q)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (Tropic.spot_intro q4 q10 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q9 7 rfl rfl) q29 q28 _ (Tropic.Mag.plus _ _ _ _ q30 _ q31) q32 :); (Tropic.Mag.finish _ _ q33 :)
                  exact byContradiction q34)⟩

theorem thenBoth (p : M.Knows o g h) (q : M.Knows o (g ⊔ h) k) : M.Knows o g (h ⊔ k) :=
  ⟨p.left,p.right.sup q.right,by rw [M.chain]; (set_option backward.isDefEq.respectTransparency false in
                                                let qq2 := delta M (g ⊔ h) k
                                                have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                let qq6 := Tropic.Step.two qq5
                                                let qq7 := Scale.R.val qq2
                                                let qq8 := Scale.R.val (delta M g h) + qq7
                                                let qq9 := Scale.R.val o.unit
                                                let qq10 : (Tropic.Basis qq5) := { base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq7) fun h => qq9) (Tropic.fork qq5 2 (fun h => qq8) fun h_1 => Scale.R.val (delta M g h)) }
                                                have qq11 := Tropic.spot_intro qq5 qq10 3 (Scale.R.val (delta M g h)) 7 rfl rfl
                                                have qq12 := Tropic.Lin.radd _ _ _ _ qq11 _ _ (Tropic.spot_intro qq5 qq10 0 qq7 7 rfl rfl) _ _ (Tropic.spot_intro qq5 qq10 2 qq8 7 rfl rfl) (@Eq.refl (Hy ℝ) qq8)
                                                have qq13 := Tropic.Lin.ofZero _ _ false qq8 _ (Tropic.Lin.rzNeg _ _ _ qq12)
                                                have qq19 := fun (qq17 : Tropic.Good qq5 false false qq9) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq9) (¬Tropic.Good qq5 true true qq9) (Tropic.Op.ltNot qq5
                                                  (Tropic.Step.zero qq5) qq9) (Iff.mp (@RTrop.lt G 0 o.unit) (@Obs.pos G o)) (Tropic.Step.of_zero qq5 qq9 true qq17)
                                                have qq29 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v o.q) qq9 qq7) (@Iff.refl _) (bill q)
                                                have qq32 := Tropic.checked qq5 qq10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 7 2)))))) 7 rfl rfl
                                                have qq34 := fun (qq1 : ¬Obs.Vanish o (delta M g h + qq2)) => have qq16 := (fun (qq15 : ¬Tropic.Cmp qq5 (Scale.v o.q) qq9 qq8) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq15) :);
                                                  have qq20 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq16) qq19 :); have qq22 := (fun (qq14 : Tropic.Cmp qq5 qq6 qq8 (Scale.R.val (delta M g h))) =>
                                                  have qq21 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _ (Tropic.spot_intro qq5 qq10 1 qq9 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@bill s G B M o g h p))
                                                  (Tropic.Step.cmp_link _ _ _ _ qq14 qq20) _ (@Tropic.Mag.plus qq5 qq10 _ _ (@Tropic.Mag.weak qq5 qq10 _ _ qq9 _ (Tropic.spot_intro qq5 qq10 1 qq9 7 rfl rfl) qq8 _
                                                  (Tropic.spot_intro qq5 qq10 2 qq8 7 rfl rfl) (byContradiction qq16) qq19 (@Tropic.Mag.rootMark qq5 _)) _ (@Tropic.Mag.weak qq5 qq10 _ qq6 qq8 _
                                                  (Tropic.spot_intro qq5 qq10 2 qq8 7 rfl rfl) _ _ qq11 qq14 qq20 (@Tropic.Mag.twoMark qq5 _))) (@Tropic.checked qq5 qq10 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq21 :) :);
                                                  have qq23 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq11 qq22 :); have qq27 := (fun (qq3 : ¬Tropic.Cmp qq5 qq6 qq8 qq7) => have qq24 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                  (Tropic.spot_intro qq5 qq10 0 qq7 7 rfl rfl) qq3 :); have qq25 := (Tropic.Lin.plus qq5 qq10 false qq8 (Tropic.Pack.spot (Nat.pow 7 3)) qq23 (Tropic.Pack.spot (Nat.pow 7 0)) qq24 :);
                                                  (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro qq5 _ 2 qq8 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ qq13 _ qq25) 0 (@Tropic.checked qq5 qq10 _ 7 rfl rfl) qq20 :) :);
                                                  have qq28 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq27) qq20 :); have qq30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq10 1 qq9 7 rfl rfl) _ _
                                                  (Tropic.spot_intro qq5 qq10 2 qq8 7 rfl rfl) (byContradiction qq16) qq19 (Tropic.Mag.rootMark qq5 (Scale.v o.q)) :); have qq31 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (Tropic.spot_intro qq5 qq10 2 qq8 7 rfl rfl) _ _ (Tropic.spot_intro qq5 qq10 0 qq7 7 rfl rfl) (byContradiction qq27) qq20 (Tropic.Mag.twoMark qq5 (Scale.v o.q)) :);
                                                  have qq33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq10 0 qq7 7 rfl rfl) _ _ (Tropic.spot_intro qq5 qq10 1 qq9 7 rfl rfl) qq29 qq28 _
                                                  (Tropic.Mag.plus _ _ _ _ qq30 _ qq31) qq32 :); (Tropic.Mag.finish _ _ qq33 :)
                                                exact byContradiction qq34)⟩

theorem both (p : M.Knows o g h) (q : M.Knows o g k) : M.Knows o g (h ⊔ k) :=
  p.thenBoth (q.up (p.left.sup p.right) le_sup_left)

theorem trans (p : M.Knows o g h) (q : M.Knows o h k) : M.Knows o g k :=
  (p.thenBoth (q.up (p.left.sup p.right) le_sup_right)).snd

theorem batchTop (hg : B.Ok g) (hh : B.Ok h)
    (p : ∀ c ∈ h, M.Knows ⊤ g {c}) : M.Knows o g h :=
  free hg hh (M.receipt hg hh fun c m _ hk l => ((p c m).up hk l).exactTop.le).le

theorem reciprocal (p : M.Knows o g h) (q : M.Knows o h g) :
    o.Vanish (M.cost g - M.cost h) := by
  have b := q.approx; rw [sup_comm] at b
  (set_option backward.isDefEq.respectTransparency false in
   have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
   let qq5 := Tropic.Step.two qq4
   let qq6 := Scale.R.val (M.cost g) - Scale.R.val (M.cost h)
   let qq7 := Scale.R.val (M.cost (g ⊔ h))
   let qq8 := qq7 - Scale.R.val (M.cost g)
   have qq9 := Tropic.Op.subRow qq4 qq7 (Scale.R.val (M.cost h))
   let qq10 := Scale.R.val o.unit
   let qq11 := qq7 - Scale.R.val (M.cost h)
   let qq12 : (Tropic.Basis qq4) := { base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq8) (Tropic.fork qq4 1 (fun h => qq10) fun h => qq6)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h_1 => Scale.R.val (M.cost h))
     fun h => Scale.R.val (M.cost g)) (Tropic.fork qq4 5 (fun h => qq11) fun h => qq7)) }
   have qq13 := Tropic.spot_intro qq4 qq12 3 (Scale.R.val (M.cost h)) 13 rfl rfl
   have qq14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq12 5 qq11 13 rfl rfl) _ _ qq13 _ _ (Tropic.spot_intro qq4 qq12 6 qq7 13 rfl rfl) qq9
   have qq15 := Tropic.spot_intro qq4 qq12 4 (Scale.R.val (M.cost g)) 13 rfl rfl
   have qq16 := Tropic.Op.subRow qq4 qq7 (Scale.R.val (M.cost g))
   have qq17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq12 0 qq8 13 rfl rfl) _ _ qq15 _ _ (Tropic.spot_intro qq4 qq12 6 qq7 13 rfl rfl) qq16
   have qq18 := Tropic.Lin.rzPlus _ _ _ qq14 _ (Tropic.Lin.rzNeg _ _ _ qq17)
   have qq19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 _ _ (@Tropic.Lin.radd qq4 _ qq6 _ (@Tropic.spot_intro qq4 _ 2 qq6 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 4 _ 13 rfl rfl)
     (@Tropic.Op.subRow qq4 _ _))) _ qq18
   have qq25 := fun (qq23 : Tropic.Good qq4 false false qq10) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq10) (¬Tropic.Good qq4 true true qq10) (Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) qq10) (Iff.mp
     (@RTrop.lt G 0 o.unit) (@Obs.pos G o)) (Tropic.Step.of_zero qq4 qq10 true qq23)
   have qq36 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v o.q) qq10 qq8) (@Iff.refl _) (approx p)
   have qq39 := Tropic.checked qq4 qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have qq41 := fun (qq1 : ¬Obs.Vanish o (M.cost g - M.cost h)) => have qq22 := (fun (qq21 : ¬Tropic.Cmp qq4 (Scale.v o.q) qq10 qq6) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq21) :); have qq26 := (Tropic.Step.cmp_link _ _ _ _
     (byContradiction qq22) qq25 :); have qq28 := (fun (qq20 : Tropic.Cmp qq4 qq5 qq6 qq11) => have qq27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 5 qq11 13 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 1 qq10 13 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) b) (Tropic.Step.cmp_link _ _ _ _ qq20 qq26) _ (@Tropic.Mag.plus qq4 qq12 _ _ (@Tropic.Mag.weak qq4 qq12 _ _ qq10 _ (Tropic.spot_intro qq4 qq12 1 qq10 13 rfl rfl) qq6 _
     (@Tropic.spot_intro qq4 qq12 2 qq6 13 rfl rfl) (byContradiction qq22) qq25 (@Tropic.Mag.rootMark qq4 _)) _ (@Tropic.Mag.weak qq4 qq12 _ qq5 qq6 _ (@Tropic.spot_intro qq4 qq12 2 qq6 13 rfl rfl) qq11 _
     (Tropic.spot_intro qq4 qq12 5 qq11 13 rfl rfl) qq20 qq26 (@Tropic.Mag.twoMark qq4 _))) (@Tropic.checked qq4 qq12 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq27 :) :); have qq29 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro qq4 qq12 5 qq11 13 rfl rfl) qq28 :); have qq34 := (fun (qq2 : ¬Tropic.Cmp qq4 qq5 qq6 qq8) => have qq30 := (Tropic.Lin.ofSmall qq4 qq12 false qq6 false qq8 (Tropic.Pack.spot (Nat.pow 13 0))
     (Tropic.spot_intro qq4 qq12 0 qq8 13 rfl rfl) qq2 :); have qq31 := (Tropic.Lin.plus qq4 qq12 false qq6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) qq29 (Tropic.Pack.spot (Nat.pow 13 0)) qq30 :);
     have qq32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq6 _ qq19) _ qq31 :); (Tropic.Lin.finish qq4 qq12 false qq6 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro qq4 _ 2 qq6 13 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
     (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) qq32 0
     (@Tropic.checked qq4 qq12 _ 13 rfl rfl) qq26 :) :); have qq35 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq34) qq26 :); have qq37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 1 qq10 13 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq12 2 qq6 13 rfl rfl) (byContradiction qq22) qq25 (Tropic.Mag.rootMark qq4 (Scale.v o.q)) :); have qq38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 2 qq6 13 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq12 0 qq8 13 rfl rfl) (byContradiction qq34) qq26 (Tropic.Mag.twoMark qq4 (Scale.v o.q)) :); have qq40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 0 qq8 13 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq12 1 qq10 13 rfl rfl) qq36 qq35 _ (Tropic.Mag.plus _ _ _ _ qq37 _ qq38) qq39 :); (Tropic.Mag.finish _ _ qq40 :)
   exact byContradiction qq41)

end Knows
end Market

variable {I J : NSA.Obj}

@[simp] theorem splice_bot (F : I ⟶ᵢ HFinset J) : splice ⊥ F = ⊥ := by (suffices q0 : ∀ {J : Type u_2} {I : Type u_1} (F : I → Finset J), Finset.biUnion ∅ F = ∅ from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 J q2) => have q7 := (Transfer.Prog.models_push _
                                                                             (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                             Finset ρ.2) _ _ q7 :); have q28 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                                             (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                                                                             (Type u_2)) _ (HFinset J) _ (fun i => Finset (q2 i)) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q26 := (fun
                                                                             (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q4 (q11.run i) → Finset (q2 (q11.run i))) (q13 : Rep q11.stage F q12) => have q14 := (Transfer.Prog.models_push _
                                                                             (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :);
                                                                             have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 I) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                                                                             (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q11.run i)) q14 (Rep.reidx q3 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2)
                                                                             (HFinset I) _ ⊥ _ (fun i => ∅) q16 q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) (Arr I (HFinset J)) _ F _ q12 q17 q13 :);
                                                                             have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@splice._proof_1 I J ⊥ F) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                                                                             (Type u_2)) _ J _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                             (@HFinset.instEmptyCollectionEl._proof_1 J) _ q20 :); have q24 := (fun (q22 : ShelfModel.Sample) => @q0 (q2 (q11.run q22)) (q4 (q11.run q22)) (q12 q22) :);
                                                                             have q25 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (splice ⊥ F) _ _ _ q19 q21) q24 :); (Transfer.doneBase q11.stage _ q25 :) :); (Transfer.discharge _ _ (Arr I
                                                                             (HFinset J)) _ _ q10 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q28 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q30 :)
                                                                           exact Transfer.doneClose _ _ q32); clear I J splice_bot F; intro J I F); simp
@[simp] theorem splice_only (F : I ⟶ᵢ HFinset J) (i) : splice {i} F = F i := by (suffices q0 : ∀ {J : Type u_2} {I : Type u_1} (i : I) (F : I → Finset J), Finset.biUnion {i} F = F i from (by
                                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                                    have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 J q2) => have q33 := (fun
                                                                                      (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) => have q32 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → q4 (q6.run i))
                                                                                      (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q6.run i))
                                                                                      (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                                                                                      (Type u_2)) _ (HFinset J) _ (fun i => Finset (q2 (q6.run i))) q9 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                                      (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ J q2 q3 q6))) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                      ρ.1.2 → ρ.2) _ _ q10 :); have q30 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → q4 (q6.run (q12.run i)) → Finset (q2 (q6.run
                                                                                      (q12.run i)))) (q14 : Rep q12.stage F q13) => have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 I i) _
                                                                                      (@Transfer.Prog.models_push _ _ _ I _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _
                                                                                      (Rep.reidx q5 q6) q12)) (@Rep.reidx _ I _ i q7 q8 q12)) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                                                      (Type u_1)) _ I _ (fun i => q4 (q6.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q5 q6) q12) :);
                                                                                      have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q6.run (q12.run i))) q16 (Rep.reidx
                                                                                      (Rep.reidx q3 q6) q12) :); have q18 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => Finset ρ.1.2)
                                                                                      (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                      Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) ({i}) (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q12.run i))⟩, q2 (q6.run (q12.run i))⟩)
                                                                                      (fun i => {q7 (q12.run i)}) q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) (Arr I
                                                                                      (HFinset J)) _ F _ q13 q18 q14 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@splice._proof_1 I J ({i}) F) _ q19 :);
                                                                                      have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HFinset J) _ (fun i => Finset (q2 (q6.run
                                                                                      (q12.run i)))) q16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q12.stage)
                                                                                      (Rep.reidx (Rep.reidx q3 q6) q12))) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (HFinset J)) _ F _ q13 q21 q14 :);
                                                                                      have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q7 (q12.run i)) q22 (Rep.reidx q8 q12) :);
                                                                                      have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (HFinset J) F i) _ q23 :); have q25 := (Transfer.tr_eq _ _ (splice {i} F)
                                                                                      (ieval F i) _ _ q20 q24 :); have q28 := (fun (q26 : ShelfModel.Sample) => @q0 (q2 (q6.run (q12.run q26))) (q4 (q6.run (q12.run q26))) (q7 (q12.run q26))
                                                                                      (q13 q26) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q25 q28) :) :); (Transfer.discharge _ _ (Arr I (HFinset J)) _ _ q11 q30 :) :);
                                                                                      (Transfer.discharge _ _ _ _ _ q5 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q33 :) :);
                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q35 :)
                                                                                    exact Transfer.doneClose _ _ q37); clear I J splice_only F i; intro J I i F); simp
@[simp] theorem splice_sup (F : I ⟶ᵢ HFinset J) (r t) :
    splice (r ⊔ t) F = splice r F ⊔ splice t F := by (suffices q0 : ∀ {J : Type u_2} {I : Type u_1} (r t : Finset I) (F : I → Finset J), Finset.biUnion (r ∪ t) F = Finset.biUnion r F ∪ Finset.biUnion t F from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q20 := Arr I (HFinset J)
                                                         have q29 := @HFinset.instUnionEl._proof_1 J (splice r F) (splice t F)
                                                         have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 J q2) => have q45 := (fun (q4 : ShelfModel.Sample → Type u_1)
                                                           (q5 : Rep q1 I q4) => have q43 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Finset (q4 (q6.run i))) (q8 : Rep q6.stage r q7) => have q41 := (fun (q9 : Reidx q6.stage)
                                                           (q10 : (i : ShelfModel.Sample) → Finset (q4 (q6.run (q9.run i)))) (q11 : Rep q9.stage t q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                           (Type u_1)) _ I _ (fun i => q4 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q5 q6) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q6) q9) :);
                                                           have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _
                                                           (HFinset J) _ (fun i => Finset (q2 (q6.run (q9.run i)))) q12 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q40 := (fun
                                                           (q17 : Reidx q9.stage) (q18 : (i : ShelfModel.Sample) → q4 (q6.run (q9.run (q17.run i))) → Finset (q2 (q6.run (q9.run (q17.run i))))) (q19 : Rep q17.stage F q18) =>
                                                           have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q6.run (q9.run (q17.run i))))
                                                           (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q9) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ r _
                                                           (fun i => q7 (q9.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q8 q9) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ t _ (fun i => q10
                                                           (q17.run i)) q22 (Rep.reidx q11 q17) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 I r t) _ q23 :); have q25 := (Transfer.Prog.models_push _
                                                           (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q6.run (q9.run (q17.run i)))) q21 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q9) q17) :);
                                                           have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ (r ⊔ t) _ (fun i => q7 (q9.run (q17.run i)) ∪ q10 (q17.run i)) q25 q24 :);
                                                           have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) q20 _ F _ q18 q26 q19 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@splice._proof_1 I J
                                                           (r ⊔ t) F) _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q6.run (q9.run (q17.run i))))
                                                           (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q9) q17) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@splice._proof_1 I J r F) _
                                                           (@Transfer.Prog.models_push _ _ _ q20 _ F _ q18 (@Transfer.Prog.models_push _ _ _ _ _ r _ _ q25 (Rep.reidx (Rep.reidx q8 q9) q17)) q19) :);
                                                           have q32 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2)
                                                           (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) (splice r F) (fun i => ⟨PUnit.unit, q2 (q6.run (q9.run (q17.run i)))⟩) (fun i => Finset.biUnion (q7 (q9.run (q17.run i)))
                                                           (q18 i)) q30 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@splice._proof_1 I J t F) _ (@Transfer.Prog.models_push _ _ _ q20 _ F _ q18
                                                           (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q25 (Rep.reidx q11 q17)) q19) :); have q34 := (@Transfer.Prog.models_push q17.stage ((ρ : (_ : PUnit.{1}) × Type u_2) × Finset ρ.2)
                                                           (fun ρ => Finset ρ.1.2) (HFinset J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2)
                                                           (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) (splice r F)) (splice t F) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q9.run (q17.run i)))⟩, Finset.biUnion (q7 (q9.run (q17.run i)))
                                                           (q18 i)⟩) (fun i => Finset.biUnion (q10 (q17.run i)) (q18 i)) q32 q33 :); have q35 := (Transfer.tr_eq _ _ (splice (r ⊔ t) F) _ _ _ q28
                                                           (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q34) :); have q38 := (fun (q36 : ShelfModel.Sample) => @q0 (q2 (q6.run (q9.run (q17.run q36)))) (q4 (q6.run (q9.run (q17.run q36)))) (q7
                                                           (q9.run (q17.run q36))) (q10 (q17.run q36)) (q18 q36) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ q20 _ _ q16 q40 :) :);
                                                           (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
                                                           (@Rep.reidx q1 _ _ I q4 q5 q6))) q41 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q4
                                                           (@Transfer.Prog.models_empty q1) q5)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q45 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q47 :)
                                                         exact Transfer.doneClose _ _ q49); clear I J splice_sup F r t; intro J I r t F); exact Finset.union_biUnion

theorem splice_mono {F : I ⟶ᵢ HFinset J} {r t} (l : r ≤ t) : splice r F ≤ splice t F :=
  sup_eq_right.mp (by rw [← splice_sup,sup_eq_right.mpr l])

theorem le_splice (F : I ⟶ᵢ HFinset J) {i} {t : HFinset I} (m : i ∈ t) : F i ≤ splice t F := by
  rw [← splice_only]; exact splice_mono (only_iff.mpr m)

theorem light_of_obs (o : Obs G) {t : HFinset I} (h : o.q.Light t) : G.Light t :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := hnatCast (HFinset.card t)
       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
       let q5 := Tropic.Step.one q4
       let q6 := Scale.v o.q
       let q8 := Tropic.Step.cost q4 q6
       have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q10 := Tropic.Op.sub q4 2 q6
       let q11 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => q6)) (Tropic.fork q4 3 (fun h => q2) (Tropic.fork q4 4 (fun h => 2) fun h => q10)) }
       have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl)
       have q13 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q12)
       let q15 := Tropic.Step.two q4
       have q18 := fun (q16 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q16)
       have q26 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.rscale q4 q11 _ _ (@Tropic.spot_intro q4 q11 4 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
         (@Tropic.Lin.radd q4 q11 q10 _ (@Tropic.spot_intro q4 q11 5 q10 11 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 2 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q6)))
       have q28 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 2 q6) (Scale.two_le o.q)
       have q29 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q11 5 q10 11 rfl rfl) q28
       have q32 := fun (q25 : ¬Tropic.Promo q4 true q5 q6) => have q27 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 11 rfl rfl) q25 :); have q30 := (Tropic.Lin.plus q4 q11 true q5 (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 2))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q29 :); (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                              (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 1 (@Tropic.checked q4 q11 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
       have q33 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q32)
       have q38 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
       have q40 := fun (q1 : ¬Scale.Mod G q2) => have q7 := (Tropic.Step.cmp_link q4 q6 q2 q5 (@Scale.Light.bound _ _ _ h) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :); have q23 := (fun (q14 : Tropic.Cmp q4 q15 q8 q5) =>
         have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) q14 q18 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q20 := (Tropic.Mag.forceMark _ _ _ _ _
         (Tropic.spot_intro q4 q11 0 q8 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q13 _ q19) (@Tropic.checked q4 q11 _ 11 rfl rfl) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 3 q2 11 rfl rfl) _ _
         (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (@Scale.Light.bound _ _ _ h) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) q20 :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) _ _
         (Tropic.spot_intro q4 q11 3 q2 11 rfl rfl) q1 q7 _ q21 (@Tropic.checked q4 q11 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :); have q24 := (Tropic.Mag.weak q4 q11 (Scale.v G) q15 q8 (Tropic.Pack.spot (Nat.pow 11 0))
         (Tropic.spot_intro q4 q11 0 q8 11 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q11 2 q6 11 rfl rfl) (Tropic.Step.cost_ub _ _ q23) q18 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
         have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (@Obs.q_mod G o) (Tropic.Step.cmp_link _ q15 _ _ q33 q7) (Tropic.Mag.rootMark q4 (Scale.v G)) :);
         have q35 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q24 _ q34) :); have q36 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q35 (@Tropic.checked q4 q11 _ 11 rfl rfl) :);
         have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (@Scale.Light.bound _ _ _ h) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) q36 :);
         have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q2 11 rfl rfl) q1 q7 _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
       exact byContradiction q40)⟩

namespace Market.Knows

/-- Combine entailments even for `o`-small arity. -/
theorem batch (hg : B.Ok g) (t : HFinset I) (F : I ⟶ᵢ HFinset (claims s))
    (ht : o.q.Light t) (p : ∀ i ∈ t, M.Knows o g (F i)) :
    M.Knows o g (splice t F) := by
  have ok := B.ok_splice t F (light_of_obs o ht) (fun i m => (p i m).right)
  refine ⟨hg,ok,?_⟩
  have e := sweepAny (law := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_pay M J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) × Finset ρ.1.2) (fun ρ =>
                                  Finset ρ.1.1.2) (fun ρ => ρ.1.2 ∪ ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ =>
                                  Finset ρ.2) (HFinset (claims s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims s)) g) J_1) (Transfer.Prog.plot_read
                                  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type 1) × Finset ρ.1.2) × (ρ.1.1.2 → Finset ρ.1.2)) (fun ρ => Finset ρ.1.1.2) (fun ρ => Finset.biUnion ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                                  ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type 1) × Finset ρ.1.2) (fun ρ => ρ.1.1.2 → Finset ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u_1) × Type 1) (fun ρ => Finset ρ.1.2) (legal_auto
                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type 1) (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I)
                                  (claims s)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto F J_1)))))) (plot_proof fun i => Budget.Ok.sup hg (Budget.Ok.down ok (splice_mono
    (x_1 i))))) o t ht
    (fun r l => M.pay (g ⊔ splice r F) (hg.sup (ok.down (splice_mono l)))) (by
      intro r l i m _
      unfold pay
      rw [splice_sup,splice_only,← sup_assoc]
      exact ((p i m).up (hg.sup (ok.down (splice_mono l))) le_sup_left).approx)
  simpa [delta,pay] using e

theorem joinAll [o.q.Small I] (hg : B.Ok g) (F : I ⟶ᵢ HFinset (claims s))
    (p : ∀ i, M.Knows o g (F i)) : M.Knows o g (gather F) := by
  have := o.q.small_hFinite I
  rw [gather_splice]
  exact batch hg _ F inferInstance fun i _ => p i

theorem inPlug (p : M.Knows o g h) (f) : M.Knows o (plug f ▷ g) (plug f ▷ h) := by
  refine ⟨p.left.inPlug _,p.right.inPlug _,?_⟩
  unfold delta
  rw [← Op.load_sup,M.inPlug (p.left.sup p.right),M.inPlug p.left]
  exact p.approx

theorem move (p : M.Knows o g h) (f) {d} (md : G.Mod d) :
    M.Knows o (g.move f d) (h.move f d) := by
  refine ⟨p.left.move _ md,p.right.move _ md,?_⟩
  unfold delta
  rw [show _ ⊔ _ = (g ⊔ h).move f d by simp [Guard.move],
    M.move (p.left.sup p.right) _ md,M.move p.left _ md]
  exact p.approx
