-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Good
public import OAI.NumberTheory.EllipticRank.Oracle.Blend

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable (z : Input) (ω : Oracle.Eye)

def score (r : Oracle.Read) : z.G.R := z.G.res (ω.eval r)

/-- Reader works: bounded, evaluates to moderate value with given residue. -/
structure Reads (r : Oracle.Read) (x : z.G.R) : Prop where
  bounded : Oracle.Bounded r
  approx : ω.eval r =ₐ[z.G.v] x.val

/-- Scenario predicate ensured by one ticket. -/
def On (p : Oracle.Worlds → Prop) := ∃ t, z.Needs t ∧ ∀ w, z.Done t w → p w

variable {z ω} {p : Oracle.Worlds → Prop} {x y : z.G.R} {r s : Oracle.Read}

theorem on_true : On z fun _ => True := ⟨_,z.needs_empty,fun _ _ => trivial⟩

theorem On.eval_ale (hp : On z p) (ω : Oracle.Eye)
    (hr : Oracle.Bounded r) (hs : Oracle.Bounded s)
    (h : ∀ w, p w → r w ≤ₐ[z.G.v] s w) :
    ω.eval r ≤ₐ[z.G.v] ω.eval s := by
  obtain ⟨t,a,b⟩ := hp
  exact z.eval_on ω a hr hs fun w hw => h w (b w hw)

/-- Inequality in residue from one-ticket comparison. -/
theorem Reads.ale (hr : Reads z ω r x) (hs : Reads z ω s y) (hp : On z p)
    (h : ∀ w, p w → r w ≤ₐ[z.G.v] s w) : x ≤ y := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Op.sub q4 (Scale.R.val x) (Scale.R.val y)
   let q6 := ω.eval r
   let q7 := ω.eval s
   let q8 := q6 - q7
   let q9 := max q8 0
   have q10 := Tropic.Op.subRow q4 (Scale.R.val x) (Scale.R.val y)
   let q11 := Tropic.Step.one q4
   let q12 := q6 - Scale.R.val x
   let q13 := q7 - Scale.R.val y
   let q14 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q11) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x)))
                                      (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q12) (Tropic.fork q4 6 (fun h => q6) fun h => q13)) (Tropic.fork q4 8 (fun h => q7) (Tropic.fork q4 9 (fun h => q8) fun h => Tropic.Op.sub q4 q9 q8))) }
   have q15 := Tropic.spot_intro q4 q14 3 (Scale.R.val y) 21 rfl rfl
   have q16 := Tropic.spot_intro q4 q14 4 (Scale.R.val x) 21 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 2 q5 21 rfl rfl) _ _ q15 _ _ q16 q10
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 5 q12 21 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q4 q14 6 q6 21 rfl rfl) (Tropic.Op.subRow q4 q6 (Scale.R.val x))
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.rzNeg _ _ _ q18)
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 7 q13 21 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q4 q14 8 q7 21 rfl rfl) (Tropic.Op.subRow q4 q7 (Scale.R.val y))
   have q21 := Tropic.Lin.radd q4 q14 q8 (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q4 q14 9 q8 21 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.spot_intro q4 q14 8 q7 21 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 21 6))
     (Tropic.spot_intro q4 q14 6 q6 21 rfl rfl) (Tropic.Op.subRow q4 q6 q7)
   have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 10 _ 21 rfl rfl) q8 _ (Tropic.spot_intro q4 q14 9 q8 21 rfl rfl) q9 _ (@Tropic.spot_intro q4 q14 0 q9 21 rfl rfl) (@Tropic.Op.subRow q4 q9 q8))
   have q23 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
   have q24 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q23)
   have q27 := Tropic.Op.leSub q4 (Scale.R.val x) (Scale.R.val y)
   let q30 := Tropic.Step.two q4
   let q33 := Scale.v z.G
   have q34 := Iff.refl (¬Scale.Tiny z.G (Scale.R.val x - Scale.R.val y))
   have q42 := @Iff.mp _ (¬Tropic.Cmp q4 q33 q11 q9) (@Iff.refl _) (On.eval_ale hp ω (bounded hr) (bounded hs) h)
   have q45 := @Iff.mp _ (¬Tropic.Cmp q4 q33 q11 q12) (@Iff.refl _) (approx hr)
   have q46 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q57 := Tropic.spot_intro q4 q14 10 (Tropic.Op.sub q4 q9 q8) 21 rfl rfl
   have q58 := Tropic.Lin.ofGood _ _ true q5 false _ _ q57 (Tropic.Op.maxX q4 q8 (Tropic.Step.zero q4))
   have q68 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q70 := fun (q1 : ¬x ≤ y) => have q29 := (fun (q26 : Tropic.Good q4 false false q5) => have q28 := (@Iff.mpr _ (Tropic.Good q4 true true q5) q27 (Tropic.Step.of_zero _ _ true q26) :); (q1 (Iff.mpr (@RTrop.le z.G x y) q28) :) :);
     have q38 := (fun (q35 : Scale.R.val x = Scale.R.val y) => have q36 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) q35) :); have q37 := (Iff.mpr (@RTrop.le z.G x y) (@Iff.mpr _
     (Tropic.Good q4 true true q5) q27 q36) :); (q1 q37 :) :); have q39 := (Iff.mpr (Iff.refl (¬Scale.R.val x = Scale.R.val y)) q38 :); have q41 := (fun (q32 : ¬Tropic.Cmp q4 q33 q11 q5) => @Iff.mp _ (¬¬Grow q33 1
     (Scale.R.val x - Scale.R.val y)) q34 (Tropic.Op.impApp _ _ (@Scale.R.gap z.G x y) q39) (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q11 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q14 2 q5 21 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.rootMark q4 q33) :); have q48 := (fun (q25 : Tropic.Promo q4 false q5 q12) =>
     have q31 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q25) q29 :); have q44 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q4 q14 2 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 5 q12 21 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q25) q29 (Tropic.Mag.twoMark q4 q33) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 5 q12 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q11 21 rfl rfl) q45 q31 _
     (Tropic.Mag.plus _ _ _ _ q43 _ q44) q46 :); (Tropic.Mag.finish _ _ q47 :) :); have q49 := (Tropic.Lin.ofNotPromo q4 q14 q5 false q12 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q4 q14 5 q12 21 rfl rfl) q48 :);
     have q50 := (Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.spot (Nat.pow 21 5)) q49 :); have q54 := (fun (q51 : Tropic.Promo q4 true q5 q13) => have q52 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q51) q29 :);
     have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 7 q13 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q11 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@approx z ω s y hs)) q52 _ (@Tropic.Mag.plus q4 q14 q33 _ q43 _
     (@Tropic.Mag.weak q4 q14 q33 q30 q5 _ (Tropic.spot_intro q4 q14 2 q5 21 rfl rfl) q13 _ (Tropic.spot_intro q4 q14 7 q13 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q51) q29 (Tropic.Mag.twoMark q4 q33)))
     (@Tropic.checked q4 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.ofNotPromo q4 q14 q5 true q13 (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro q4 q14 7 q13 21 rfl rfl) q54 :); have q63 := (fun
     (q61 : Tropic.Good q4 true true q5) => have q62 := (Iff.mpr (@RTrop.le z.G x y) (@Iff.mpr _ _ q27 q61) :); (q1 q62 :) :); have q65 := (fun (q2 : ¬Tropic.Promo q4 true q5 q9) => have q56 := (Tropic.Lin.ofNotPromo q4 q14 q5 true q9
     (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q4 q14 0 q9 21 rfl rfl) q2 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q56 (Tropic.Pack.spot (Nat.pow 21 10)) q58 :);
     have q60 := (Tropic.Lin.plus q4 q14 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q55 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 10))) q59 :);
     (Tropic.Lin.finish q4 q14 true q5 true (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q4 _ 2 q5 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5))
     (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))))) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q60) 0 (@Tropic.checked q4 q14 _ 21 rfl rfl) q63 :) :);
     have q66 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65) :); have q67 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q4 q14 2 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 0 q9 21 rfl rfl) q66 q29
     (Tropic.Mag.twoMark q4 q33) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q11 21 rfl rfl) q42 (Tropic.Step.cmp_link _ q30 _ _ q66 q29) _
     (Tropic.Mag.plus _ _ _ _ q43 _ q67) q68 :); (Tropic.Mag.finish _ _ q69 :)
   exact Classical.byContradiction q70)

theorem Reads.le (hr : Reads z ω r x) (hs : Reads z ω s y) (hp : On z p)
    (h : ∀ w, p w → r w ≤ s w) : x ≤ y :=
  hr.ale hs hp fun w e => by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              let q4 := ieval r w - ieval s w
                              let q5 := max q4 0
                              let q6 := Tropic.Step.zero q3
                              let q7 := Tropic.Op.sub q3 q5 q6
                              let q8 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q5 q4) fun h => q4) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3 (fun h => q7) fun h =>
                                q6)) }
                              have q9 := Tropic.spot_intro q3 q8 0 (Tropic.Op.sub q3 q5 q4) 11 rfl rfl
                              have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
                              have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 3 q7 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 q6)
                              have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
                              have q13 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q6)
                              have q14 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) q13
                              have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q12) (Tropic.Pack.spot (Nat.pow 11 4)) q14
                              have q16 := @Iff.mp _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 (ieval r w) (ieval s w)) (h _ e)
                              have q17 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) q16
                              let q21 := Tropic.Step.one q3
                              have q25 := fun (q23 : Tropic.Good q3 false false q21) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q23)
                              have q27 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) rfl
                              have q31 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                (Nat.pow 11 2)) 1))) 11 rfl rfl
                              have q43 := fun (q1 : ¬AlmostLE (Scale.v z.G) (ieval r w) (ieval s w)) => have q22 := (fun (q20 : ¬Tropic.Cmp q3 (Scale.v z.G) q21 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q25 :); have q33 := (fun (q19 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q5 q7) => have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                (Tropic.spot_intro q3 q8 3 q7 11 rfl rfl) q19 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q27 (Tropic.Pack.spot (Nat.pow 11 3)) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _
                                (@Tropic.Lin.ofZero q3 q8 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q29 :); (Tropic.Lin.finish q3 q8 false q5 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Pack.plus
                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q30 0 q31 q26 :) :); have q35 := (fun (q18 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 q4)) => Tropic.Step.cmp_link _ _ _ _
                                (Classical.byContradiction q33) q26 (Tropic.Op.maxComp q3 q4 q6 q18) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 11 1))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q36) :); have q41 := (fun (q38 : Tropic.Good q3 true true q7) =>
                                have q39 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q3 q4 q6) q38 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 q39 :) :);
                                (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q37) 0 (@Tropic.checked q3 q8 _ 11 rfl rfl) q41 :)
                              exact Classical.byContradiction q43)

theorem Reads.aeq (hr : Reads z ω r x) (hs : Reads z ω s y) (hp : On z p)
    (h : ∀ w, p w → r w =ₐ[z.G.v] s w) : x = y :=
  (hr.ale hs hp fun w e => by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                               let q4 := Tropic.Step.one q3
                               let q5 := ieval r w - ieval s w
                               have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.G) q4 q5) (@Iff.refl _) (h _ e)
                               let q8 := max q5 0
                               let q9 := Tropic.Step.zero q3
                               let q10 := Tropic.Op.sub q3 q8 q9
                               let q11 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => q8)) (Tropic.fork q3 3 (fun h => q10) (Tropic.fork q3 4 (fun h =>
                                 Tropic.Op.sub q3 q8 q5) fun h => q9)) }
                               have q12 := Tropic.spot_intro q3 q11 4 (Tropic.Op.sub q3 q8 q5) 11 rfl rfl
                               have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q3 q11 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q8 11 rfl rfl) (Tropic.Op.subRow q3 q8 q5)
                               have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 3 q10 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 5 q9 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q8 11 rfl rfl) (Tropic.Op.subRow q3 q8 q9)
                               have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
                               have q16 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q9)
                               have q17 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q3 q11 5 q9 11 rfl rfl) q16
                               have q18 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q15) (Tropic.Pack.spot (Nat.pow 11 5)) q17
                               let q22 := Tropic.Step.two q3
                               have q26 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q3 q11 5 q9 11 rfl rfl) rfl
                               have q30 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 11 2)) 1))) 11 rfl rfl
                               have q47 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                               have q49 := fun (q1 : ¬AlmostLE (Scale.v z.G) (ieval r w) (ieval s w)) => have q24 := (fun (q23 : ¬Tropic.Cmp q3 (Scale.v z.G) q4 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :);
                                 have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q32 := (fun (q21 : ¬Tropic.Cmp q3 q22 q8 q10) =>
                                 have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q11 3 q10 11 rfl rfl) q21 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q26 (Tropic.Pack.spot
                                 (Nat.pow 11 3)) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q11 _ q8 _ (Tropic.Lin.rzNeg _ _ _ q14)) _ q28 :); (Tropic.Lin.finish q3 q11 false q8 false (Tropic.Pack.spot
                                 (Nat.pow 11 2)) (Tropic.spot_intro q3 q11 2 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) q29 0 q30 q25 :) :); have q34 := (fun
                                 (q20 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q8 q5)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q25 (Tropic.Op.maxComp q3 q5 q9 q20) :); have q35 := (Tropic.Step.of_zero _ _ true
                                 (Classical.byContradiction q34) :); have q40 := (fun (q37 : Tropic.Good q3 true true q10) => have q38 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q3 q5 q9) q37 :); (Tropic.Step.cmp_link _ _ _ _
                                 (Classical.byContradiction q32) q25 q38 :) :); have q42 := (fun (q7 : ¬Tropic.Promo q3 true q10 q5) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q11 0 q5 11 rfl rfl) q7 :);
                                 have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q12 q35) :);
                                 (Tropic.Lin.finish q3 q11 true q10 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q3 _ 3 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q36) 0 (@Tropic.checked q3 q11 _ 11 rfl rfl) q40 :) :); have q43 := (Tropic.Step.promo_cmp _ _ _ _
                                 (Classical.byContradiction q42) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q25 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q11 1 q4 11 rfl rfl) _ _
                                 (Tropic.spot_intro q3 q11 2 q8 11 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.rootMark q3 (Scale.v z.G)) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _
                                 (@Tropic.Mag.plus q3 q11 _ _ (@Tropic.Mag.weak q3 q11 _ q22 q8 _ (Tropic.spot_intro q3 q11 2 q8 11 rfl rfl) q10 _ (Tropic.spot_intro q3 q11 3 q10 11 rfl rfl) (Classical.byContradiction q32) q25
                                 (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q11 _ q22 q10 _ (Tropic.spot_intro q3 q11 3 q10 11 rfl rfl) q5 _ (Tropic.spot_intro q3 q11 0 q5 11 rfl rfl) q43 q44 (@Tropic.Mag.twoMark q3 _))) :);
                                 have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q11 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q4 11 rfl rfl) q6 (Tropic.Step.cmp_link _ q22 _ _ q43 q44) _ q46 q47 :);
                                 (Tropic.Mag.finish _ _ q48 :)
                               exact Classical.byContradiction q49)).antisymm
    (hs.ale hr hp fun w e => by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 let q4 := Tropic.Step.one q3
                                 have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.G) q4 (ieval r w - ieval s w)) (@Iff.refl _) (h _ e)
                                 let q7 := ieval s w - ieval r w
                                 let q8 := max q7 0
                                 let q9 := Tropic.Step.zero q3
                                 let q10 := Tropic.Op.sub q3 q8 q9
                                 let q11 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => ieval r w - ieval s w) fun h => q4) (Tropic.fork q3 2 (fun h => q8) fun h => q10))
                                                                    (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => q7) fun h => ieval r w) (Tropic.fork q3 6 (fun h => ieval s w) (Tropic.fork q3 7 (fun h => Tropic.Op.sub q3 q8 q7) fun h =>
                                   q9))) }
                                 have q12 := Tropic.spot_intro q3 q11 5 (ieval r w) 17 rfl rfl
                                 have q13 := Tropic.spot_intro q3 q11 6 (ieval s w) 17 rfl rfl
                                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 4 q7 17 rfl rfl) _ _ q12 _ _ q13 (Tropic.Op.subRow q3 (ieval s w) (ieval r w))
                                 have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 q11 7 _ 17 rfl rfl) _ _ (Tropic.spot_intro q3 q11 4 q7 17 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q8 17 rfl rfl) (Tropic.Op.subRow q3 q8 q7)
                                 have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                 have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 q10 _ (@Tropic.spot_intro q3 q11 3 q10 17 rfl rfl) q9 _ (@Tropic.spot_intro q3 q11 8 q9 17 rfl rfl) q8 _
                                   (Tropic.spot_intro q3 q11 2 q8 17 rfl rfl) (@Tropic.Op.subRow q3 q8 q9))) _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 0 _ 17 rfl rfl) _ _ q13 _ _ q12
                                   (@Tropic.Op.subRow q3 _ _)))
                                 have q18 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                 have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q9)
                                 have q20 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q3 q11 8 q9 17 rfl rfl) q19
                                 have q21 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.spot (Nat.pow 17 8)) q20
                                 let q24 := Tropic.Step.two q3
                                 have q25 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 q10 _ (@Tropic.spot_intro q3 q11 3 q10 17 rfl rfl) q9 _ (Tropic.spot_intro q3 q11 8 q9 17 rfl rfl) q8 _
                                   (Tropic.spot_intro q3 q11 2 q8 17 rfl rfl) (@Tropic.Op.subRow q3 q8 q9)))
                                 have q26 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q3 q11 8 q9 17 rfl rfl) rfl
                                 have q38 := Tropic.spot_intro q3 q11 0 (ieval r w - ieval s w) 17 rfl rfl
                                 have q50 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
                                 have q52 := fun (q1 : ¬AlmostLE (Scale.v z.G) (ieval s w) (ieval r w)) => have q30 := (fun (q29 : ¬Tropic.Cmp q3 (Scale.v z.G) q4 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :);
                                   have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q5) :); have q33 := (fun (q23 : ¬Tropic.Cmp q3 q24 q8 q10) =>
                                   have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q11 3 q10 17 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q26 (Tropic.Pack.spot
                                   (Nat.pow 17 3)) q27 :); (Tropic.Lin.finish q3 q11 false q8 false (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q3 q11 2 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8))
                                   (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q3 q11 _ 17 rfl rfl) q31 :) :); have q35 := (fun (q22 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q8 q7)) =>
                                   Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 (Tropic.Op.maxComp q3 q7 q9 q22) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :);
                                   have q37 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q3 q11 7 _ 17 rfl rfl) q36 :); have q43 := (fun (q40 : Tropic.Good q3 true true q10) => have q41 := (Tropic.Step.sign_zero _ q10
                                   (Tropic.Op.maxY q3 q7 q9) q40 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 q41 :) :); have q45 := (fun (q6 : ¬Tropic.Promo q3 false q10 (ieval r w - ieval s w)) =>
                                   have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q37 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q6) :);
                                   (Tropic.Lin.finish q3 q11 true q10 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro q3 _ 3 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q39) 0 (@Tropic.checked q3 q11 _ 17 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_cmp _ _ _ _
                                   (Classical.byContradiction q45) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q11 1 q4 17 rfl rfl) _ _
                                   (Tropic.spot_intro q3 q11 2 q8 17 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q5) (Tropic.Mag.rootMark q3 (Scale.v z.G)) :); have q49 := (Tropic.Mag.plus _ _ _ _ q48 _
                                   (@Tropic.Mag.plus q3 q11 _ _ (@Tropic.Mag.weak q3 q11 _ q24 q8 _ (Tropic.spot_intro q3 q11 2 q8 17 rfl rfl) q10 _ (Tropic.spot_intro q3 q11 3 q10 17 rfl rfl) (Classical.byContradiction q33) q31
                                   (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q11 _ q24 q10 _ (Tropic.spot_intro q3 q11 3 q10 17 rfl rfl) _ _ q38 q46 q47 (@Tropic.Mag.twoMark q3 _))) :);
                                   have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q3 q11 1 q4 17 rfl rfl) q5 (Tropic.Step.cmp_link _ q24 _ _ q46 q47) _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
                                 exact Classical.byContradiction q52))

theorem Reads.eq (hr : Reads z ω r x) (hs : Reads z ω s y) (hp : On z p)
    (h : ∀ w, p w → r w = s w) : x = y :=
  hr.aeq hs hp fun w e => by (set_option backward.isDefEq.respectTransparency false in
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.one q4
                              have q8 := @Iff.mp _ (Tropic.Good q4 false false (ieval r w - ieval s w)) (Tropic.Op.eqSub q4 (ieval r w) (ieval s w)) (h _ e)
                              have q12 := fun (q1 : ¬AlmostEq (Scale.v z.G) (ieval r w) (ieval s w)) => have q7 := (fun (q6 : ¬Tropic.Cmp q4 (Scale.v z.G) q5 (ieval r w - ieval s w)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q6) :);
                                have q10 := (fun (q2 : ¬Tropic.Good q4 false false q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q2 q8 :); have q11 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q10) :);
                                (Tropic.Step.pos_one _ q11 :)
                              exact Classical.byContradiction q12)

theorem Reads.mod (hr : Reads z ω r x) : z.G.Mod (ω.eval r) := by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := ω.eval r
                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                   have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) (Tropic.Step.one q4) (q2 - Scale.R.val x)) (@Iff.refl _) (approx hr)
                                                                   let q7 := Tropic.Step.two q4
                                                                   have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                     q2 - Scale.R.val x) fun h => Scale.R.val x) }) 2 (q2 - Scale.R.val x) 7 rfl rfl
                                                                   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                     q2 - Scale.R.val x) fun h => Scale.R.val x) }) 3 (Scale.R.val x) 7 rfl rfl
                                                                   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                     q2 - Scale.R.val x) fun h => Scale.R.val x) }) 1 q2 7 rfl rfl
                                                                   have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q4 q2 (Scale.R.val x))
                                                                   have q12 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                                   have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                     q2 - Scale.R.val x) fun h => Scale.R.val x) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                                   have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                     q2 - Scale.R.val x) fun h => Scale.R.val x) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                   have q27 := fun (q1 : ¬Scale.Mod z.G q2) => have q16 := (fun (q13 : Tropic.Cmp q4 q7 q2 (Scale.R.val x)) => have q14 := (Tropic.Mag.plus _ _ _ _
                                                                     (@Tropic.Mag.weak q4 _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) (@Scale.R.mod _ x) (@Tropic.Step.cmp_link q4 q7 q2 _ q13 (@Tropic.Step.cmp_z q4 _ q2 _ q1))
                                                                     (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q7 q2 _ q10 _ _ q9 q13 (@Tropic.Step.cmp_z q4 _ q2 _ q1) (@Tropic.Mag.twoMark q4 _)) :);
                                                                     have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) _ _ q10 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q14 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                                                     (Tropic.Mag.finish _ _ q15 :) :); have q18 := (Tropic.Step.cmp_z q4 (Scale.v z.G) q2 (Tropic.Step.one q4) q1 :); have q20 := (fun (q6 : ¬Tropic.Cmp q4 q7 q2
                                                                     (q2 - Scale.R.val x)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q16) (Tropic.Pack.spot
                                                                     (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q6) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _
                                                                     (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q18 :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q18 :);
                                                                     have q23 := (Tropic.Mag.strong _ _ (Scale.v z.G) _ _ _ q8 _ _ q22 q5 q21 :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ _ q7 q2 _ q10 _ _ q8
                                                                     (Classical.byContradiction q20) q18 (@Tropic.Mag.twoMark q4 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q10 q1
                                                                     (Tropic.Step.cmp_z _ _ _ _ q5) _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                                   exact Classical.byContradiction q27)

theorem Reads.score_eq (hr : Reads z ω r x) : score z ω r = x := by
  unfold score; (set_option backward.isDefEq.respectTransparency false in
                 let q2 := ω.eval r
                 let q3 := Scale.res z.G q2
                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                 let q7 := Tropic.Step.one q6
                 let q9 := Tropic.Step.two q6
                 let q10 := Scale.R.val q3
                 let q11 := q2 - q10
                 let q12 := Tropic.Op.sub q6 q10 (Scale.R.val x)
                 let q13 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q7) fun h => q12)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q2) fun h => Scale.R.val x)
                   (Tropic.fork q6 5 (fun h => q2 - Scale.R.val x) fun h => q10)) }
                 have q14 := Tropic.spot_intro q6 q13 5 (q2 - Scale.R.val x) 13 rfl rfl
                 have q15 := Tropic.spot_intro q6 q13 4 (Scale.R.val x) 13 rfl rfl
                 have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q6 q13 3 q2 13 rfl rfl) (Tropic.Op.subRow q6 q2 (Scale.R.val x))
                 have q17 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q16)
                 have q19 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q7 (q2 - Scale.R.val x)) (@Iff.refl _) (approx hr)
                 have q31 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) 13 rfl rfl
                 have q33 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v z.G) q2 q7) => have q24 := (fun (q18 : Tropic.Cmp q6 q9 q2 (Scale.R.val x)) => have q20 := (Tropic.Step.cmp_link _ _ _ _ q18 (Tropic.Step.cmp_z _ _ _ _ q4) :);
                   have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q6 q13 1 q7 13 rfl rfl) (@Scale.R.mod z.G x) q20 (Tropic.Mag.rootMark q6 (Scale.v z.G)) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q6 q13 3 q2 13 rfl rfl) _ _ q15 q18 (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.twoMark q6 (Scale.v z.G)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 q7 13 rfl rfl) _ _
                   (Tropic.spot_intro q6 q13 3 q2 13 rfl rfl) q4 (Tropic.Step.cmp_z _ _ _ _ q19) _ (Tropic.Mag.plus _ _ _ _ q21 _ q22) (@Tropic.checked q6 q13 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :) :); have q27 := (fun
                   (q8 : ¬Tropic.Cmp q6 q9 q2 (q2 - Scale.R.val x)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q24) (Tropic.Pack.spot (Nat.pow 13 5))
                   (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q8) :); (Tropic.Lin.finish q6 q13 false q2 false (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q6 _ 3 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                   (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q25) 0 (@Tropic.checked q6 q13 _ 13 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q4) :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _
                   (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q4) :); have q29 := (Tropic.Mag.strong _ _ (Scale.v z.G) _ _ _ (Tropic.spot_intro q6 q13 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 q2 13 rfl rfl) q4
                   (Tropic.Step.cmp_z _ _ _ _ q19) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 3 q2 13 rfl rfl) _ _ q14 (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.twoMark q6
                   (Scale.v z.G)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q6 q13 1 q7 13 rfl rfl) q19 q28 _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) q31 :); (Tropic.Mag.finish _ _ q32 :)
                 have q34 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q2) (Classical.byContradiction q33)
                 have q35 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q7 q11) (@Iff.refl _) q34
                 have q37 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q11 _ (@Tropic.spot_intro q6 q13 0 q11 13 rfl rfl) q10 _ (@Tropic.spot_intro q6 q13 6 q10 13 rfl rfl) q2 _
                   (Tropic.spot_intro q6 q13 3 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 q10)))
                 have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q12 _ (Tropic.spot_intro q6 q13 2 q12 13 rfl rfl) _ _ q15 q10 _ (@Tropic.spot_intro q6 q13 6 q10 13 rfl rfl)
                   (@Tropic.Op.subRow q6 q10 _))) _ q37
                 have q60 := fun (q1 : ¬q3 = x) => have q42 := (fun (q40 : Tropic.Good q6 false false q12) => q1 (@Iff.mpr _ _ (@RTrop.eq _ q3 x) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 q10 _) q40)) :); have q45 := (fun
                   (q44 : q10 = Scale.R.val x) => q1 (@Iff.mpr _ _ (@RTrop.eq _ q3 x) q44) :); have q46 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G q3 x) (Iff.mpr (@Iff.refl _) q45) :); have q48 := (fun (q43 : ¬Tropic.Cmp q6
                   (Scale.v z.G) q7 q12) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 (q10 - Scale.R.val x)) (@Iff.refl _) q46 (@Iff.mpr _ _ (@Iff.refl _) q43) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q6 q13 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q12 13 rfl rfl) (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.rootMark q6 (Scale.v z.G)) :); have q52 := (fun
                   (q39 : Tropic.Cmp q6 q9 q12 (q2 - Scale.R.val x)) => have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q12 13 rfl rfl) _ _ q14 q39 q42 (Tropic.Mag.twoMark q6 (Scale.v z.G)) :);
                   have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q6 q13 1 q7 13 rfl rfl) q19 (Tropic.Step.cmp_link _ _ _ _ q39 q42) _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) (@Tropic.checked q6 q13 _ 13 rfl rfl) :);
                   (Tropic.Mag.finish _ _ q51 :) :); have q57 := (fun (q36 : ¬Tropic.Cmp q6 q9 q12 q11) => have q53 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 0 q11 13 rfl rfl) q36 :);
                   have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q52) (Tropic.Pack.spot (Nat.pow 13 0)) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _
                   (Tropic.Lin.ofZero _ _ false q12 _ q38) _ q54 :); (Tropic.Lin.finish q6 q13 false q12 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q13 2 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q55 0
                   (@Tropic.checked q6 q13 _ 13 rfl rfl) q42 :) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q42 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _
                   (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q35 q58 _ (@Tropic.Mag.plus q6 q13 _ _ q49 _ (@Tropic.Mag.weak q6 q13 _ q9 q12 _ (Tropic.spot_intro q6 q13 2 q12 13 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 0 q11 13 rfl rfl)
                   (Classical.byContradiction q57) q42 (Tropic.Mag.twoMark q6 (Scale.v z.G)))) (@Tropic.checked q6 q13 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :)
                 exact Classical.byContradiction q60)

theorem Reads.add (hr : Reads z ω r x) (hs : Reads z ω s y) :
    Reads z ω (r+s) (x+y) :=
  ⟨hr.bounded.add hs.bounded,
   by rw [Oracle.Observer.eval_add]; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := ω.eval r + ω.eval s
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := Tropic.Step.two q5
                                      let q7 := q2 - Scale.R.val (x + y)
                                      let q8 := ω.eval s - Scale.R.val y
                                      let q9 := Tropic.Step.one q5
                                      let q10 := ω.eval r - Scale.R.val x
                                      let q11 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => ω.eval r)
                                                                         fun h => ω.eval s))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q2) fun h => Scale.R.val x) (Tropic.fork q5 7 (fun h => Scale.R.val y) (Tropic.fork q5 8 (fun h =>
                                        Scale.R.val x + Scale.R.val y) fun h => q10))) }
                                      have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 (ω.eval r) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 (ω.eval s) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 q2 19 rfl rfl) (@Eq.refl
                                        (Hy ℝ) q2)
                                      have q13 := Tropic.spot_intro q5 q11 6 (Scale.R.val x) 19 rfl rfl
                                      have q14 := Tropic.spot_intro q5 q11 7 (Scale.R.val y) 19 rfl rfl
                                      have q15 := Tropic.spot_intro q5 q11 8 (Scale.R.val x + Scale.R.val y) 19 rfl rfl
                                      have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (@Eq.refl (Hy ℝ) (Scale.R.val x + Scale.R.val y))
                                      have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q16
                                      have q18 := Tropic.Op.subRow q5 q2 (Scale.R.val x + Scale.R.val y)
                                      have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q5 q11 5 q2 19 rfl rfl) q18
                                      have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q5 q11 3 (ω.eval r) 19 rfl rfl)
                                        (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (@Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q5 q11 4 (ω.eval s) 19 rfl rfl)
                                        (@Tropic.Op.subRow q5 _ _)))
                                      have q21 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
                                      have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q9 q8) (@Iff.refl _) (approx hs)
                                      have q27 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q9 q10) (@Iff.refl _) (approx hr)
                                      have q30 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 19 2)))))) 19 rfl rfl
                                      have q41 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 19 2)))))) 19 rfl rfl
                                      have q43 := fun (q1 : ¬AlmostEq (Scale.v z.G) q2 (Scale.R.val (x + y))) => have q24 := (fun (q23 : ¬Tropic.Cmp q5 (Scale.v z.G) q9 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :);
                                        have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q9 19 rfl rfl) _ _
                                        (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.rootMark q5 (Scale.v z.G)) :); have q32 := (fun
                                        (q22 : Tropic.Cmp q5 q6 q7 q10) => have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) q22 q26 (Tropic.Mag.twoMark q5
                                        (Scale.v z.G)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q9 19 rfl rfl) q27 (Tropic.Step.cmp_link _ _ _ _ q22 q26) _
                                        (Tropic.Mag.plus _ _ _ _ q28 _ q29) q30 :); (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Lin.ofSmall q5 q11 false q7 false q10 (Tropic.Pack.spot (Nat.pow 19 9))
                                        (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) q32 :); have q38 := (fun (q3 : ¬Tropic.Cmp q5 q6 q7 q8) => have q34 := (Tropic.Lin.ofSmall q5 q11 false q7 false q8 (Tropic.Pack.spot (Nat.pow 19 0))
                                        (Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) q3 :); have q35 := (Tropic.Lin.plus q5 q11 false q7 (Tropic.Pack.spot (Nat.pow 19 9)) q33 (Tropic.Pack.spot (Nat.pow 19 0)) q34 :);
                                        have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q21) _ q35 :); (Tropic.Lin.finish q5 q11 false q7 false (Tropic.Pack.spot (Nat.pow 19 2))
                                        (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                        (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 0)))) q36 0 (@Tropic.checked q5 q11 _ 19 rfl rfl) q26 :) :);
                                        have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q26 :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) _ _
                                        (Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) (Classical.byContradiction q38) q26 (Tropic.Mag.twoMark q5 (Scale.v z.G)) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q9 19 rfl rfl) q25 q39 _ (Tropic.Mag.plus _ _ _ _ q28 _ q40) q41 :); (Tropic.Mag.finish _ _ q42 :)
                                      exact Classical.byContradiction q43)⟩

theorem Reads.sub (hr : Reads z ω r x) (hs : Reads z ω s y) :
    Reads z ω (r-s) (x-y) :=
  ⟨hr.bounded.sub hs.bounded,
   by rw [Oracle.Observer.eval_sub]; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := Scale.v z.G
                                      let q3 := ω.eval r
                                      let q4 := q3 - ω.eval s
                                      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                      let q8 := Tropic.Step.two q7
                                      let q9 := q4 - Scale.R.val (x - y)
                                      let q10 := ω.eval s - Scale.R.val y
                                      let q11 := Tropic.Step.one q7
                                      let q12 := q3 - Scale.R.val x
                                      let q13 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q11) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3 (fun h => q4)
                                                                         fun h => ω.eval s))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q3) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q7 7 (fun h => Scale.R.val y)
                                        (Tropic.fork q7 8 (fun h => Scale.R.val x) fun h => q12))) }
                                      have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 3 q4 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 (ω.eval s) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 5 q3 19 rfl rfl)
                                        (Tropic.Op.subRow q7 q3 (ω.eval s))
                                      have q15 := Tropic.spot_intro q7 q13 6 (Scale.R.val x - Scale.R.val y) 19 rfl rfl
                                      have q16 := Tropic.spot_intro q7 q13 7 (Scale.R.val y) 19 rfl rfl
                                      have q17 := Tropic.spot_intro q7 q13 8 (Scale.R.val x) 19 rfl rfl
                                      have q18 := Tropic.Op.subRow q7 (Scale.R.val x) (Scale.R.val y)
                                      have q19 := Tropic.Lin.radd q7 q13 (Scale.R.val x - Scale.R.val y) (Tropic.Pack.spot (Nat.pow 19 6)) q15 (Scale.R.val y) (Tropic.Pack.spot (Nat.pow 19 7)) q16 (Scale.R.val x) (Tropic.Pack.spot
                                        (Nat.pow 19 8)) q17 q18
                                      have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q19
                                      have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q7 q13 5 q3 19 rfl rfl) (Tropic.Op.subRow q7 q3 (Scale.R.val x))
                                      have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q10 _ (@Tropic.spot_intro q7 q13 0 q10 19 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q7 q13 4
                                        (ω.eval s) 19 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
                                      have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q9 _ (@Tropic.spot_intro q7 q13 2 q9 19 rfl rfl) _ _ q15 q4 _ (Tropic.spot_intro q7 q13 3 q4 19 rfl rfl)
                                        (@Tropic.Op.subRow q7 q4 _))) _ q22
                                      have q24 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23)
                                      have q28 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q11 q10) (@Iff.refl _) (approx hs)
                                      have q30 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q11 q12) (@Iff.refl _) (approx hr)
                                      have q33 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 19 2)))))) 19 rfl rfl
                                      have q43 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 19 2)))))) 19 rfl rfl
                                      have q45 := fun (q1 : ¬AlmostEq q2 q4 (Scale.R.val (x - y))) => have q27 := (fun (q26 : ¬Tropic.Cmp q7 q2 q11 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q29 := (Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q9 19 rfl rfl)
                                        (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.rootMark q7 q2) :); have q35 := (fun (q25 : Tropic.Cmp q7 q8 q9 q12) => have q32 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (Tropic.spot_intro q7 q13 2 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) q25 q29 (Tropic.Mag.twoMark q7 q2) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q11 19 rfl rfl) q30 (Tropic.Step.cmp_link _ _ _ _ q25 q29) _ (Tropic.Mag.plus _ _ _ _ q31 _ q32) q33 :);
                                        (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofSmall q7 q13 false q9 true q12 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) q35 :); have q40 := (fun
                                        (q5 : ¬Tropic.Cmp q7 q8 q9 q10) => have q37 := (Tropic.Lin.ofSmall q7 q13 false q9 false q10 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q7 q13 0 q10 19 rfl rfl) q5 :);
                                        have q38 := (Tropic.Lin.plus q7 q13 false q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q36 (Tropic.Pack.spot (Nat.pow 19 0)) q37 :); (Tropic.Lin.finish q7 q13 false q9 true
                                        (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q7 _ 2 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                        (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                                        (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
                                        (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0))))
                                        (Tropic.Lin.plus _ _ _ _ _ q24 _ q38) 0 (@Tropic.checked q7 q13 _ 19 rfl rfl) q29 :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q29 :);
                                        have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 2 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q10 19 rfl rfl) (Classical.byContradiction q40) q29 (Tropic.Mag.twoMark q7 q2) :);
                                        have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q11 19 rfl rfl) q28 q41 _ (Tropic.Mag.plus _ _ _ _ q31 _ q42) q43 :);
                                        (Tropic.Mag.finish _ _ q44 :)
                                      exact Classical.byContradiction q45)⟩

theorem Reads.mul (hr : Reads z ω r x) {a} (ha : z.G.Mod a) :
    Reads z ω (a • r) (z.G.res a * x) :=
  ⟨hr.bounded.smul a, by
    rw [Oracle.Observer.eval_smul]
    have e : z.G.res (ω.eval r) = x := hr.score_eq
    rw [← e, ← Scale.res_mul ha hr.mod]
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := fun (q1 : ¬AlmostEq (Scale.v z.G) (a * ω.eval r) (Scale.R.val (Scale.res z.G (a * ω.eval r)))) => q1 (@Tropic.Op.impApp _ _ (@Scale.res_approx _ _) (@Scale.Mod.mul _ a _ ha (@mod z ω x r hr)))
     exact Classical.byContradiction q3)⟩

theorem reads_const {a} (ha : z.G.Mod a) :
    Reads z ω (iconst _ a) (z.G.res a) :=
  ⟨Oracle.bounded_const _,by rw [Oracle.Observer.eval_const]; (set_option backward.isDefEq.respectTransparency false in
                                                               have q3 := fun (q1 : ¬AlmostEq (Scale.v z.G) a (Scale.R.val (Scale.res z.G a))) => q1 (@Tropic.Op.impApp _ _ (@Scale.res_approx _ a) ha)
                                                               exact Classical.byContradiction q3)⟩

theorem reads_zero :
    Reads z ω (iconst _ 0) 0 := ⟨Oracle.bounded_const _, by simp; (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                   have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                                                                   have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q3 }) 0 (0 - 0) 5 rfl rfl
                                                                   have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q3 }) 1 (Tropic.Step.zero q3) 5 rfl rfl
                                                                   have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                                                   let q9 := Tropic.Step.one q3
                                                                   have q13 := fun (q11 : Tropic.Good q3 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                                                   have q16 := fun (q1 : ¬AlmostEq (Scale.v z.G) 0 0) => have q10 := (fun (q8 : ¬Tropic.Cmp q3 (Scale.v z.G) q9 (0 - 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :);
                                                                     have q14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) q13 :);
                                                                     (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ (Tropic.Lin.ofZero _ _ false (0 - 0) _ q7) 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
                                                                   exact Classical.byContradiction q16)⟩

theorem reads_score (hr : Oracle.Bounded r) (hm : z.G.Mod (ω.eval r)) :
    Reads z ω r (score z ω r) := ⟨hr, by unfold score; (set_option backward.isDefEq.respectTransparency false in
                                                        have q3 := fun (q1 : ¬AlmostEq (Scale.v z.G) (ω.eval r) (Scale.R.val (Scale.res z.G (ω.eval r)))) => q1 (@Tropic.Op.impApp _ _ (@Scale.res_approx _ _) hm)
                                                        exact Classical.byContradiction q3)⟩

theorem Reads.pull (hr : Reads z ω r x) (hs : Oracle.Bounded s) (hp : On z p)
    (h : ∀ w, p w → s w =ₐ[z.G.v] r w) : Reads z ω s x := by
  refine ⟨hs, ?_⟩
  have := hp.eval_ale ω hs hr.bounded fun w e => by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                     let q4 := Tropic.Step.one q3
                                                     let q5 := ieval s w - ieval r w
                                                     have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.G) q4 q5) (@Iff.refl _) (h _ e)
                                                     let q8 := max q5 0
                                                     let q9 := Tropic.Step.zero q3
                                                     let q10 := Tropic.Op.sub q3 q8 q9
                                                     let q11 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => q8)) (Tropic.fork q3 3 (fun h => q10)
                                                       (Tropic.fork q3 4 (fun h => Tropic.Op.sub q3 q8 q5) fun h => q9)) }
                                                     have q12 := Tropic.spot_intro q3 q11 4 (Tropic.Op.sub q3 q8 q5) 11 rfl rfl
                                                     have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q3 q11 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q8 11 rfl rfl) (Tropic.Op.subRow q3 q8 q5)
                                                     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 3 q10 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 5 q9 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q8 11 rfl rfl)
                                                       (Tropic.Op.subRow q3 q8 q9)
                                                     have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                     have q16 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q9)
                                                     have q17 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q3 q11 5 q9 11 rfl rfl) q16
                                                     have q18 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q15) (Tropic.Pack.spot (Nat.pow 11 5)) q17
                                                     let q22 := Tropic.Step.two q3
                                                     have q26 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q3 q11 5 q9 11 rfl rfl) rfl
                                                     have q30 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                       (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
                                                     have q47 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                     have q49 := fun (q1 : ¬AlmostLE (Scale.v z.G) (ieval s w) (ieval r w)) => have q24 := (fun (q23 : ¬Tropic.Cmp q3 (Scale.v z.G) q4 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :);
                                                       have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q32 := (fun (q21 : ¬Tropic.Cmp q3 q22 q8 q10) =>
                                                       have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q11 3 q10 11 rfl rfl) q21 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q26
                                                       (Tropic.Pack.spot (Nat.pow 11 3)) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q11 _ q8 _ (Tropic.Lin.rzNeg _ _ _ q14)) _ q28 :);
                                                       (Tropic.Lin.finish q3 q11 false q8 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q11 2 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) q29 0 q30 q25 :) :); have q34 := (fun (q20 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q8 q5)) => Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q32) q25 (Tropic.Op.maxComp q3 q5 q9 q20) :); have q35 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q34) :); have q40 := (fun
                                                       (q37 : Tropic.Good q3 true true q10) => have q38 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q3 q5 q9) q37 :); (Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q32) q25 q38 :) :); have q42 := (fun (q7 : ¬Tropic.Promo q3 true q10 q5) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                       (Tropic.spot_intro q3 q11 0 q5 11 rfl rfl) q7 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q19 (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q12 q35) :); (Tropic.Lin.finish q3 q11 true q10 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q3 _ 3 q10 11 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q36) 0 (@Tropic.checked q3 q11 _ 11 rfl rfl) q40 :) :); have q43 := (Tropic.Step.promo_cmp _ _ _ _
                                                       (Classical.byContradiction q42) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q25 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro q3 q11 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q8 11 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.rootMark q3
                                                       (Scale.v z.G)) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q3 q11 _ _ (@Tropic.Mag.weak q3 q11 _ q22 q8 _ (Tropic.spot_intro q3 q11 2 q8 11 rfl rfl) q10 _
                                                       (Tropic.spot_intro q3 q11 3 q10 11 rfl rfl) (Classical.byContradiction q32) q25 (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q11 _ q22 q10 _
                                                       (Tropic.spot_intro q3 q11 3 q10 11 rfl rfl) q5 _ (Tropic.spot_intro q3 q11 0 q5 11 rfl rfl) q43 q44 (@Tropic.Mag.twoMark q3 _))) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q3 q11 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q4 11 rfl rfl) q6 (Tropic.Step.cmp_link _ q22 _ _ q43 q44) _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :)
                                                     exact Classical.byContradiction q49)
  have := hp.eval_ale ω hr.bounded hs fun w e => by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                     let q4 := Tropic.Step.one q3
                                                     have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.G) q4 (ieval s w - ieval r w)) (@Iff.refl _) (h _ e)
                                                     let q7 := ieval r w - ieval s w
                                                     let q8 := max q7 0
                                                     let q9 := Tropic.Step.zero q3
                                                     let q10 := Tropic.Op.sub q3 q8 q9
                                                     let q11 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => ieval s w - ieval r w) fun h => q4) (Tropic.fork q3 2 (fun h => q8)
                                                                                        fun h => q10)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => q7) fun h => ieval s w) (Tropic.fork q3 6 (fun h => ieval r w) (Tropic.fork q3 7 (fun h =>
                                                       Tropic.Op.sub q3 q8 q7) fun h => q9))) }
                                                     have q12 := Tropic.spot_intro q3 q11 5 (ieval s w) 17 rfl rfl
                                                     have q13 := Tropic.spot_intro q3 q11 6 (ieval r w) 17 rfl rfl
                                                     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 4 q7 17 rfl rfl) _ _ q12 _ _ q13 (Tropic.Op.subRow q3 (ieval r w) (ieval s w))
                                                     have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 q11 7 _ 17 rfl rfl) _ _ (Tropic.spot_intro q3 q11 4 q7 17 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q8 17 rfl rfl)
                                                       (Tropic.Op.subRow q3 q8 q7)
                                                     have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                                     have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 q10 _ (@Tropic.spot_intro q3 q11 3 q10 17 rfl rfl) q9 _
                                                       (@Tropic.spot_intro q3 q11 8 q9 17 rfl rfl) q8 _ (Tropic.spot_intro q3 q11 2 q8 17 rfl rfl) (@Tropic.Op.subRow q3 q8 q9))) _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 _ _
                                                       (@Tropic.spot_intro q3 q11 0 _ 17 rfl rfl) _ _ q13 _ _ q12 (@Tropic.Op.subRow q3 _ _)))
                                                     have q18 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                                     have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q9)
                                                     have q20 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q3 q11 8 q9 17 rfl rfl) q19
                                                     have q21 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.spot (Nat.pow 17 8)) q20
                                                     let q24 := Tropic.Step.two q3
                                                     have q25 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 q10 _ (@Tropic.spot_intro q3 q11 3 q10 17 rfl rfl) q9 _
                                                       (Tropic.spot_intro q3 q11 8 q9 17 rfl rfl) q8 _ (Tropic.spot_intro q3 q11 2 q8 17 rfl rfl) (@Tropic.Op.subRow q3 q8 q9)))
                                                     have q26 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q3 q11 8 q9 17 rfl rfl) rfl
                                                     have q38 := Tropic.spot_intro q3 q11 0 (ieval s w - ieval r w) 17 rfl rfl
                                                     have q50 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
                                                     have q52 := fun (q1 : ¬AlmostLE (Scale.v z.G) (ieval r w) (ieval s w)) => have q30 := (fun (q29 : ¬Tropic.Cmp q3 (Scale.v z.G) q4 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :);
                                                       have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (@Tropic.Step.cmp_z q3 _ q4 _ (@Iff.mp _ _ (@Iff.refl _) this)) :); have q33 := (fun
                                                       (q23 : ¬Tropic.Cmp q3 q24 q8 q10) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q11 3 q10 17 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.spot (Nat.pow 17 8)) q26 (Tropic.Pack.spot (Nat.pow 17 3)) q27 :); (Tropic.Lin.finish q3 q11 false q8 false (Tropic.Pack.spot (Nat.pow 17 2))
                                                       (Tropic.spot_intro q3 q11 2 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 8)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0
                                                       (@Tropic.checked q3 q11 _ 17 rfl rfl) q31 :) :); have q35 := (fun (q22 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q8 q7)) => Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q33) q31 (Tropic.Op.maxComp q3 q7 q9 q22) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :);
                                                       have q37 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q3 q11 7 _ 17 rfl rfl) q36 :); have q43 := (fun (q40 : Tropic.Good q3 true true q10) =>
                                                       have q41 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q3 q7 q9) q40 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 q41 :) :); have q45 := (fun
                                                       (q6 : ¬Tropic.Promo q3 false q10 (ieval s w - ieval r w)) => have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q37 (Tropic.Pack.spot
                                                       (Nat.pow 17 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q6) :); (Tropic.Lin.finish q3 q11 true q10 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro q3 _ 3 q10 17 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot
                                                       (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 4)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
                                                       (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
                                                       (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))
                                                       (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q39) 0 (@Tropic.checked q3 q11 _ 17 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_cmp _ _ _ _
                                                       (Classical.byContradiction q45) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro q3 q11 1 q4 17 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q8 17 rfl rfl) (Classical.byContradiction q30) (@Tropic.Step.cmp_z q3 _ q4 _ (@Iff.mp _ _ (@Iff.refl _) this))
                                                       (Tropic.Mag.rootMark q3 (Scale.v z.G)) :); have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.plus q3 q11 _ _ (@Tropic.Mag.weak q3 q11 _ q24 q8 _
                                                       (Tropic.spot_intro q3 q11 2 q8 17 rfl rfl) q10 _ (Tropic.spot_intro q3 q11 3 q10 17 rfl rfl) (Classical.byContradiction q33) q31 (@Tropic.Mag.twoMark q3 _)) _
                                                       (@Tropic.Mag.weak q3 q11 _ q24 q10 _ (Tropic.spot_intro q3 q11 3 q10 17 rfl rfl) _ _ q38 q46 q47 (@Tropic.Mag.twoMark q3 _))) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _
                                                       (Tropic.spot_intro q3 q11 1 q4 17 rfl rfl) q5 (Tropic.Step.cmp_link _ q24 _ _ q46 q47) _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
                                                     exact Classical.byContradiction q52)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := ω.eval s
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := ω.eval r
   let q7 := q6 - q2
   let q8 := max q7 0
   let q9 := Tropic.Op.sub q5 q8 q7
   let q10 := q2 - q6
   let q11 := max q10 0
   let q12 := Tropic.Step.one q5
   let q13 := q2 - Scale.R.val x
   let q14 := Tropic.Step.zero q5
   let q15 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q11) (Tropic.fork q5 1 (fun h => q12) fun h => q13)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => q10)
                                      (Tropic.fork q5 5 (fun h => q6) fun h => q2))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q11 q10) (Tropic.fork q5 8 (fun h => q7) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10
     (fun h => Tropic.Op.sub q5 q8 q14) fun h => q14) (Tropic.fork q5 12 (fun h => Scale.R.val x) fun h => q6 - Scale.R.val x))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 4 q10 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 q2 21 rfl rfl) (Tropic.Op.subRow q5 q2 q6)
   have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 7 _ 21 rfl rfl) q10 _ (Tropic.spot_intro q5 q15 4 q10 21 rfl rfl) q11 _ (@Tropic.spot_intro q5 q15 0 q11 21 rfl rfl)
     (@Tropic.Op.subRow q5 q11 q10))
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 8 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 q2 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 21 rfl rfl) (Tropic.Op.subRow q5 q6 q2)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q9 _ (@Tropic.spot_intro q5 q15 3 q9 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q15 8 q7 21 rfl rfl) q8 _ (@Tropic.spot_intro q5 q15 9 q8 21 rfl rfl)
     (@Tropic.Op.subRow q5 q8 q7))) _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 10 _ 21 rfl rfl) q14 _ (@Tropic.spot_intro q5 q15 11 q14 21 rfl rfl) q8 _ (@Tropic.spot_intro q5 q15 9 q8 21 rfl rfl)
     (@Tropic.Op.subRow q5 q8 q14))
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   have q21 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q14)
   have q22 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q15 11 q14 21 rfl rfl) q21
   have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q22
   let q26 := Tropic.Step.two q5
   have q27 := Tropic.spot_intro q5 q15 12 (Scale.R.val x) 21 rfl rfl
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) _ _ q27 _ _ (Tropic.spot_intro q5 q15 6 q2 21 rfl rfl) (Tropic.Op.subRow q5 q2 (Scale.R.val x))
   have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 13 _ 21 rfl rfl) _ _ q27 q6 _ (Tropic.spot_intro q5 q15 5 q6 21 rfl rfl) (@Tropic.Op.subRow q5 q6 _)))
   have q30 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q9 _ (@Tropic.spot_intro q5 q15 3 q9 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q15 8 q7 21 rfl rfl) q8 _
     (@Tropic.spot_intro q5 q15 9 q8 21 rfl rfl) (@Tropic.Op.subRow q5 q8 q7)))
   have q31 := Tropic.Lin.ofZero _ _ false q13 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30)
   have q32 := Tropic.spot_intro q5 q15 13 (q6 - Scale.R.val x) 21 rfl rfl
   have q36 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q12 q8) (@Iff.refl _) this
   have q52 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q15 7 _ 21 rfl rfl) (Tropic.Op.maxX q5 q10 q14)
   have q64 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q12 q11) (@Iff.refl _) qi1
   have q65 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q67 := fun (q1 : ¬AlmostEq (Scale.v z.G) q2 (Scale.R.val x)) => have q35 := (fun (q34 : ¬Tropic.Cmp q5 (Scale.v z.G) q12 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q39 := (fun (q33 : Tropic.Cmp q5 q26 q13 (q6 - Scale.R.val x)) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q5 q15 1 q12 21 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@approx z ω r x hr)) (Tropic.Step.cmp_link _ _ _ _ q33 q37) _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ _ q12 _ (Tropic.spot_intro q5 q15 1 q12 21 rfl rfl) q13 _
     (Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q36) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q15 _ q26 q13 _ (Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) _ _ q32 q33 q37
     (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q15 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.plus _ _ _ _ _ q31 (Tropic.Pack.spot (Nat.pow 21 13))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q32 q39) :); have q43 := (fun (q41 : Tropic.Cmp q5 q26 q13 q8) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 9 q8 21 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 1 q12 21 rfl rfl) q36 (Tropic.Step.cmp_link _ _ _ _ q41 q37) _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ _ q12 _ (Tropic.spot_intro q5 q15 1 q12 21 rfl rfl) q13 _
     (Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q36) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q15 _ q26 q13 _ (Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) q8 _
     (Tropic.spot_intro q5 q15 9 q8 21 rfl rfl) q41 q37 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q15 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :); have q44 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q15 9 q8 21 rfl rfl) q43 :); have q48 := (fun (q25 : ¬Tropic.Cmp q5 q26 q13 q9) => have q45 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q15 3 q9 21 rfl rfl) q25 :);
     have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q44 (Tropic.Pack.spot (Nat.pow 21 3)) q45 :); (Tropic.Lin.finish q5 q15 false q13 false (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))
     (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q46) 0 (@Tropic.checked q5 q15 _ 21 rfl rfl) q37 :) :); have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q37 :);
     have q50 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q8 q14) true (Tropic.Op.maxComp q5 q7 q14 q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q5 q15 10 _ 21 rfl rfl) q50 :);
     have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 7)) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q51 :); have q58 := (fun (q55 : Tropic.Good q5 true true q9) => have q56 := (Tropic.Step.sign_zero _ q9
     (Tropic.Op.maxX q5 q7 q14) q55 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q37 q56 :) :); have q60 := (fun (q3 : ¬Tropic.Promo q5 true q9 q11) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 0 q11 21 rfl rfl) q3 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q24 _ q53 :); (Tropic.Lin.finish q5 q15 true q9 true (Tropic.Pack.spot (Nat.pow 21 3))
     (@Tropic.spot_intro q5 _ 3 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot
     (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q54) 0 (@Tropic.checked q5 q15 _ 21 rfl rfl) q58 :) :); have q61 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q60) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q36)
     (Tropic.Mag.rootMark q5 (Scale.v z.G)) :); have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q26 q13 _ (Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) q9 _
     (Tropic.spot_intro q5 q15 3 q9 21 rfl rfl) (Classical.byContradiction q48) q37 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q15 _ q26 q9 _ (Tropic.spot_intro q5 q15 3 q9 21 rfl rfl) q11 _
     (Tropic.spot_intro q5 q15 0 q11 21 rfl rfl) q61 q49 (@Tropic.Mag.twoMark q5 _))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q12 21 rfl rfl) q64
     (Tropic.Step.cmp_link _ q26 _ _ q61 q49) _ q63 q65 :); (Tropic.Mag.finish _ _ q66 :)
   exact Classical.byContradiction q67)

theorem reads_between (hr : Reads z ω r x) (hs : Reads z ω s y)
    {t} (ht : Oracle.Bounded t) (hp : On z p)
    (h : ∀ w, p w → r w ≤ t w ∧ t w ≤ s w) : Reads z ω t (score z ω t) := by
  apply reads_score ht
  have := hp.eval_ale ω hr.bounded ht fun w e => by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                     let q4 := ieval r w - ieval t w
                                                     let q5 := max q4 0
                                                     let q6 := Tropic.Step.zero q3
                                                     let q7 := Tropic.Op.sub q3 q5 q6
                                                     let q8 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q5 q4) fun h => q4) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3
                                                       (fun h => q7) fun h => q6)) }
                                                     have q9 := Tropic.spot_intro q3 q8 0 (Tropic.Op.sub q3 q5 q4) 11 rfl rfl
                                                     have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
                                                     have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 3 q7 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl)
                                                       (Tropic.Op.subRow q3 q5 q6)
                                                     have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                     have q13 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q6)
                                                     have q14 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) q13
                                                     have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q12) (Tropic.Pack.spot (Nat.pow 11 4)) q14
                                                     have q16 := @Iff.mp _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 (ieval r w) (ieval t w)) (And.left (h _ e))
                                                     have q17 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) q16
                                                     let q21 := Tropic.Step.one q3
                                                     have q25 := fun (q23 : Tropic.Good q3 false false q21) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q23)
                                                     have q27 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) rfl
                                                     have q31 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                       (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
                                                     have q43 := fun (q1 : ¬AlmostLE (Scale.v z.G) (ieval r w) (ieval t w)) => have q22 := (fun (q20 : ¬Tropic.Cmp q3 (Scale.v z.G) q21 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                                       have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q25 :); have q33 := (fun (q19 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q5 q7) =>
                                                       have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q8 3 q7 11 rfl rfl) q19 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q27
                                                       (Tropic.Pack.spot (Nat.pow 11 3)) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q8 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q29 :);
                                                       (Tropic.Lin.finish q3 q8 false q5 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q30 0 q31 q26 :) :); have q35 := (fun (q18 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 q4)) => Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q33) q26 (Tropic.Op.maxComp q3 q4 q6 q18) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :);
                                                       have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                       (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q36) :); have q41 := (fun (q38 : Tropic.Good q3 true true q7) => have q39 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q3 q4 q6) q38 :);
                                                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 q39 :) :);
                                                       (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q37) 0
                                                          (@Tropic.checked q3 q8 _ 11 rfl rfl) q41 :)
                                                     exact Classical.byContradiction q43)
  have := hp.eval_ale ω ht hs.bounded fun w e => by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                     let q4 := ieval t w - ieval s w
                                                     let q5 := max q4 0
                                                     let q6 := Tropic.Step.zero q3
                                                     let q7 := Tropic.Op.sub q3 q5 q6
                                                     let q8 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q5 q4) fun h => q4) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3
                                                       (fun h => q7) fun h => q6)) }
                                                     have q9 := Tropic.spot_intro q3 q8 0 (Tropic.Op.sub q3 q5 q4) 11 rfl rfl
                                                     have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
                                                     have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 3 q7 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl)
                                                       (Tropic.Op.subRow q3 q5 q6)
                                                     have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                     have q13 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q6)
                                                     have q14 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) q13
                                                     have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q12) (Tropic.Pack.spot (Nat.pow 11 4)) q14
                                                     have q16 := @Iff.mp _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 (ieval t w) (ieval s w)) (And.right (h _ e))
                                                     have q17 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) q16
                                                     have q23 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) rfl
                                                     have q27 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                       (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
                                                     have q39 := fun (q1 : ¬AlmostLE (Scale.v z.G) (ieval t w) (ieval s w)) => have q21 := (fun (q20 : ¬Tropic.Cmp q3 (Scale.v z.G) (Tropic.Step.one q3) q5) => q1 (@Iff.mpr _ _
                                                       (@Iff.refl _) q20) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (@Tropic.Step.cmp_z q3 _ _ _ (@Iff.mp _ _ (@Iff.refl _) this)) :); have q29 := (fun
                                                       (q19 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q5 q7) => have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q8 3 q7 11 rfl rfl) q19 :);
                                                       have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q23 (Tropic.Pack.spot (Nat.pow 11 3)) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _
                                                       (@Tropic.Lin.ofZero q3 q8 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q25 :); (Tropic.Lin.finish q3 q8 false q5 false (Tropic.Pack.spot (Nat.pow 11 2))
                                                       (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q26 0 q27 q22 :) :); have q31 := (fun
                                                       (q18 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 q4)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q22 (Tropic.Op.maxComp q3 q4 q6 q18) :);
                                                       have q32 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q31) :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q17
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q32) :); have q37 := (fun (q34 : Tropic.Good q3 true true q7) =>
                                                       have q35 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q3 q4 q6) q34 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q22 q35 :) :);
                                                       (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q33) 0
                                                          (@Tropic.checked q3 q8 _ 11 rfl rfl) q37 :)
                                                     exact Classical.byContradiction q39)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := ω.eval t
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := max (q2 - ω.eval s) 0
   let q7 := Tropic.Op.sub q5 q6 (q2 - ω.eval s)
   let q8 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q2) fun h => max (ω.eval r - q2) 0)) (Tropic.fork q5 3 (fun h => q7)
                                     (Tropic.fork q5 4 (fun h => ω.eval r - q2) fun h => ω.eval r))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 (max (ω.eval r - q2) 0) (ω.eval r - q2)) (Tropic.fork q5 7 (fun h =>
     q2 - ω.eval s) fun h => ω.eval s)) (Tropic.fork q5 9 (fun h => q6) (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 q6 (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5))) }
   have q9 := Tropic.spot_intro q5 q8 4 (ω.eval r - q2) 23 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q8 5 (ω.eval r) 23 rfl rfl) (Tropic.Op.subRow q5 (ω.eval r) q2)
   have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 6 _ 23 rfl rfl) _ _ q9 _ _ (@Tropic.spot_intro q5 q8 2 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q12 := Tropic.spot_intro q5 q8 7 (q2 - ω.eval s) 23 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q8 8 (ω.eval s) 23 rfl rfl) _ _ (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) (Tropic.Op.subRow q5 q2 (ω.eval s))
   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 q7 _ (@Tropic.spot_intro q5 q8 3 q7 23 rfl rfl) _ _ q12 q6 _ (@Tropic.spot_intro q5 q8 9 q6 23 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _
     (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 11 _ 23 rfl rfl) q6 _ (@Tropic.spot_intro q5 q8 9 q6 23 rfl rfl) (@Tropic.Op.subRow q5 q6 _))
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11) _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
   have q16 := Tropic.spot_intro q5 q8 11 (Tropic.Step.zero q5) 23 rfl rfl
   have q17 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
   have q18 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q16 (Tropic.Step.of_zero _ _ true q17)
   have q20 := Tropic.spot_intro q5 q8 0 (Tropic.Step.one q5) 23 rfl rfl
   have q21 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) (Tropic.Step.one q5) q6) (@Iff.refl _) this
   let q23 := Tropic.Step.two q5
   have q24 := Tropic.Lin.rzPlus _ _ _ q13 _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 q7 _ (@Tropic.spot_intro q5 q8 3 q7 23 rfl rfl) _ _ q12 q6 _ (@Tropic.spot_intro q5 q8 9 q6 23 rfl rfl) (@Tropic.Op.subRow q5 q6 _)))
   have q56 := Tropic.Op.maxX q5 (ω.eval r - q2) (Tropic.Step.zero q5)
   have q57 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q5 q8 6 _ 23 rfl rfl) q56
   have q58 := Tropic.spot_intro q5 q8 10 (Tropic.Op.sub q5 q6 (Tropic.Step.zero q5)) 23 rfl rfl
   have q64 := Tropic.Op.maxX q5 (q2 - ω.eval s) (Tropic.Step.zero q5)
   have q70 := Tropic.spot_intro q5 q8 2 (max (ω.eval r - q2) 0) 23 rfl rfl
   have q71 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) (Tropic.Step.one q5) (max (ω.eval r - q2) 0)) (@Iff.refl _) qi1
   have q74 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
   have q76 := fun (q1 : ¬Scale.Mod z.G q2) => have q26 := (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 (Tropic.Step.one q5) q1 :); have q30 := (fun (q25 : Tropic.Cmp q5 q23 q2 (ω.eval s)) => have q27 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q8 8 (ω.eval s) 23 rfl rfl) _ _ q20 (Reads.mod hs) (Tropic.Step.cmp_link _ _ _ _ q25 q26) (Tropic.Mag.rootMark q5 (Scale.v z.G)) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q8 8 (ω.eval s) 23 rfl rfl) q25 q26 (Tropic.Mag.twoMark q5 (Scale.v z.G)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _
     (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q21) _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) (@Tropic.checked q5 q8 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :);
     have q31 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q8 8 (ω.eval s) 23 rfl rfl) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 8))) q31 :); have q35 := (fun (q33 : Tropic.Cmp q5 q23 q2 q6) => have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q21) _
     (@Tropic.Mag.plus q5 q8 _ _ (@Tropic.Mag.strong q5 q8 _ _ q6 _ (Tropic.spot_intro q5 q8 9 q6 23 rfl rfl) _ _ q20 q21 (@Tropic.Step.cmp_link q5 q23 q2 q6 q33 q26)) _ (@Tropic.Mag.weak q5 q8 _ q23 q2 _
     (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) q6 _ (Tropic.spot_intro q5 q8 9 q6 23 rfl rfl) q33 q26 (Tropic.Mag.twoMark q5 (Scale.v z.G)))) (@Tropic.checked q5 q8 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :);
     have q36 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q8 9 q6 23 rfl rfl) q35 :); have q40 := (fun (q22 : ¬Tropic.Cmp q5 q23 q2 q7) => have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q8 3 q7 23 rfl rfl) q22 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q36 (Tropic.Pack.spot (Nat.pow 23 3)) q37 :); (Tropic.Lin.finish q5 q8 false q2 true
     (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q38) 0
     (@Tropic.checked q5 q8 _ 23 rfl rfl) q26 :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q26 :); have q46 := (fun (q19 : Tropic.Promo q5 false q7 (ω.eval r)) =>
     have q42 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q19) q41 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q8 5 (ω.eval r) 23 rfl rfl) _ _ q20 (Reads.mod hr) q42 (Tropic.Mag.rootMark q5
     (Scale.v z.G)) :); have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.plus q5 q8 _ _ (@Tropic.Mag.weak q5 q8 _ q23 q2 _ (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q8 3 q7 23 rfl rfl)
     (Classical.byContradiction q40) q26 (Tropic.Mag.twoMark q5 (Scale.v z.G))) _ (@Tropic.Mag.weak q5 q8 _ q23 q7 _ (Tropic.spot_intro q5 q8 3 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q8 5 (ω.eval r) 23 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q19) q41 (Tropic.Mag.twoMark q5 (Scale.v z.G)))) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q21) _ q44
     (@Tropic.checked q5 q8 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q8 5 (ω.eval r) 23 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 11))) q18 (Tropic.Pack.spot (Nat.pow 23 5)) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q15) _ q48 :); have q53 := (fun (q50 : Tropic.Promo q5 true q7 (ω.eval s)) =>
     have q51 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q50) q41 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q8 8 (ω.eval s) 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) q30 q51 _ (@Tropic.Mag.plus q5 q8 q23 _ (@Tropic.Mag.weak q5 q8 q23 q23 q2 _ (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q8 3 q7 23 rfl rfl)
     (Classical.byContradiction q40) q26 (@Tropic.Mag.rootMark q5 q23)) _ (@Tropic.Mag.weak q5 q8 q23 q23 q7 _ (Tropic.spot_intro q5 q8 3 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q8 8 (ω.eval s) 23 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q50) q41 (@Tropic.Mag.rootMark q5 q23))) (@Tropic.checked q5 q8 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q8 8
     (ω.eval s) 23 rfl rfl) q53 :); have q59 := (Tropic.Op.maxComp q5 (q2 - ω.eval s) (Tropic.Step.zero q5) q41 :); have q60 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q6 (Tropic.Step.zero q5)) true q59 :);
     have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q58 q60) :); have q66 := (fun (q63 : Tropic.Good q5 true true q7) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q26 (Tropic.Step.sign_zero _ q7 q64 q63) :); have q68 := (fun (q3 : ¬Tropic.Promo q5 true q7 (max (ω.eval r - q2) 0)) => have q55 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (@Tropic.Lin.ofNotPromo q5 q8 q7 _ _ _ (@Tropic.spot_intro q5 q8 2 _ 23 rfl rfl) q3) :);
     have q62 := (Tropic.Lin.plus _ _ _ _ _ q49 _ (Tropic.Lin.plus _ _ _ _ _ q55 _ q61) :); (Tropic.Lin.finish q5 q8 true q7 true (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro q5 _ 3 q7 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
     (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) q62 0 (@Tropic.checked q5 q8 _ 23 rfl rfl) q66 :) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q68) :); have q72 := (Tropic.Mag.strong _ _ (Scale.v z.G) _ _ _ q70 _ _ q20 q71 (Tropic.Step.cmp_link _ q23 _ _ q69 q41) :); have q73 := (Tropic.Mag.plus _ _ _ _ q72 _ (@Tropic.Mag.plus q5 q8 _ _
     (@Tropic.Mag.weak q5 q8 _ q23 q2 _ (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q8 3 q7 23 rfl rfl) (Classical.byContradiction q40) q26 (Tropic.Mag.twoMark q5 (Scale.v z.G))) _ (@Tropic.Mag.weak q5 q8 _ q23 q7 _
     (Tropic.spot_intro q5 q8 3 q7 23 rfl rfl) _ _ q70 q69 q41 (Tropic.Mag.twoMark q5 (Scale.v z.G)))) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q8 1 q2 23 rfl rfl) q1
     (Tropic.Step.cmp_z _ _ _ _ q21) _ q73 q74 :); (Tropic.Mag.finish _ _ q75 :)
   exact Classical.byContradiction q76)

variable {I : Obj}

/-- Can take weighted sum of readers. -/
theorem reads_blend (μ : HMeasure I) [HMeasure.SlimSupport μ] [z.G.ModMass μ]
    (r : I ⟶ᵢ Oracle.Read) {f : I → z.G.R} (h : ∀ i, Reads z ω (r i) (f i)) :
    Reads z ω (Oracle.blend μ r) (reval μ f) := by
  constructor
  · have allB : ∀ i, Oracle.Bounded (r i) := fun i => (h i).bounded
    (suffices q0 : ∀ {x11 : Type u_1}, ∀ (x12 : x11 → Oracle.World → ℝ), (∀ (i : x11), @Exists ℝ (fun (b : ℝ) => ∀ (w : Oracle.World), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _
       (x12 i w)) b)) → ∀ (x14 : FMeasure x11), @Exists ℝ (fun (b : ℝ) => ∀ (w : Oracle.World), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ ((fun w => x14.eval fun i => x12 i w) w)) b) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q5 := GermKit.U.standard Type
        let q7 := fixed ℝ
        let q47 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty Oracle.Worlds) q7
        have q114 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Oracle.World) :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q7 _ (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q112 := (fun
          (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Oracle.Read _ (fun i => Oracle.World → ℝ) q4 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q110 := (fun (q12 : Reidx q1)
          (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → Oracle.World → ℝ) (q14 : Rep q12.stage r q13) => have q59 := (fun (q15 : Obj.El I) (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → q2 (q12.run (q16.run i)))
          (q18 : Rep q16.stage q15 q17) => have q57 := (fun (q19 : Obj.El q7) (q20 : Reidx q16.stage) (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q20.stage q19 q21) =>
          have q55 : (∀ (q23 : Obj.El Oracle.Worlds) (q24 : Reidx q20.stage) (q25 : ShelfModel.Sample → Oracle.World), Rep q24.stage (α := fun (i : ShelfModel.Sample) => Oracle.World) q23 q25 → Transfer.Tr q24.stage (Transfer.Prog.readProp
            ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun
            (ρ : (_ : Unit) × ℝ) => ℝ) q7 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q7 Transfer.Prog.empty |ieval (ieval r q15) q23|) q19)) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst
            (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |q13 (q16.run (q20.run (q24.run i))) (q17 (q20.run (q24.run i))) (q25 i)|) (q21 (q24.run i)))) : ℝ)
            (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |q13 (q16.run (q20.run (q24.run i))) (q17 (q20.run (q24.run i))) (q25 i)|) (q21
            (q24.run i))) : ℝ)) := (fun (q23 : Obj.El Oracle.Worlds) (q24 : Reidx q20.stage) (q25 : ShelfModel.Sample → Oracle.World) (q26 : Rep q24.stage q23 q25) => let q27 := (ieval (ieval r q15) q23 :);
          have q28 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q27 :); have q36 := (fun (q29 : ShelfModel.Stage) => have q34 := (fun (q30 : ShelfModel.Sample → ℝ) (q31 : Rep q29 q27 q30) =>
          have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q27 _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q7 _ q32 (@Transfer.tr_std q29 Type ℝ) :);
          (Transfer.doneBase q29 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℝ) q34 :) :); have q37 := (@ieval._proof_1 Oracle.Worlds q7 (ieval r q15) q23 :); have q38 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q12) q16) q20) q24 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q12.run (q16.run (q20.run (q24.run i)))))
          (@Transfer.Prog.models_empty q24.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q24.stage)
          (@Transfer.tr_std q24.stage Type Oracle.World) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q7 _ (fun i => ℝ) q40 (@Transfer.tr_std q24.stage Type ℝ) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Oracle.Read _ (fun i => Oracle.World → ℝ) q39 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Oracle.Read) _ r _
          (fun i => q13 (q16.run (q20.run (q24.run i)))) q43 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q13 q14 q16) q20) q24) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q15 _ (fun i => q17
          (q20.run (q24.run i))) q44 (Rep.reidx (Rep.reidx q18 q20) q24) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Oracle.Read r q15) _ q45 :); have q48 := (@Transfer.Prog.models_push q24.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q7) q47 (ieval r q15) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => q13 (q16.run (q20.run (q24.run i))) (q17 (q20.run
          (q24.run i)))) q41 q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q23 _ q25 q48 q26 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q27 _ (fun i => q13 (q16.run (q20.run
          (q24.run i))) (q17 (q20.run (q24.run i))) (q25 i)) (@Transfer.Prog.models_empty q24.stage) (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q49) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q50 :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (|q27|) _ (fun i => |q13 (q16.run (q20.run (q24.run i))) (q17 (q20.run (q24.run i))) (q25 i)|) (@Transfer.Prog.models_empty q24.stage)
          (Transfer.rep_rewrite _ _ _ q28 _ _ q51) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q19 _ (fun i => q21 (q24.run i)) q52 (Rep.reidx q22 q24) :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q53 :) :); (@Transfer.tr_all q20.stage Oracle.Worlds (fun i => Oracle.World) (fun w => |ieval (ieval r q15) w| ≤ q19) (fun i w => |q13 (q16.run (q20.run i)) (q17 (q20.run i)) w| ≤ q21 i)
          (@Transfer.tr_std q20.stage Type Oracle.World) q55 :) :); (Transfer.tr_ex _ _ (fun b => ∀ (w : Obj.El Oracle.Worlds), |ieval (ieval r q15) w| ≤ b) (fun i b => ∀ (w : Oracle.World), |q13 (q16.run i) (q17 i) w| ≤ b)
          (@Transfer.tr_std q16.stage Type ℝ) q57 :) :); have q60 := (Transfer.tr_all _ _ (fun i => Oracle.Bounded (ieval r i)) (fun i i_1 => ∃ b, ∀ (w : Oracle.World), |q13 i i_1 w| ≤ b) (Rep.reidx q3 q12) q59 :); have q109 := (fun
          (q61 : Reidx q12.stage) (q62 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q12.run (q61.run i))), ∃ b, ∀ (w : Oracle.World), |q13 (q61.run i) i_1 w| ≤ b) => have q107 := (fun (q63 : Reidx q61.stage)
          (q64 : (i : ShelfModel.Sample) → FMeasure (q2 (q12.run (q61.run (q63.run i))))) (q65 : Rep q63.stage μ q64) => have q102 := (fun (q66 : Obj.El q7) (q67 : Reidx q63.stage) (q68 : ShelfModel.Sample → ℝ)
          (q69 : Rep q67.stage q66 q68) => have q85 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q61) q63) q67 :);
          have q100 : (∀ (q70 : Obj.El Oracle.Worlds) (q71 : Reidx q67.stage) (q72 : ShelfModel.Sample → Oracle.World), Rep q71.stage (α := fun (i : ShelfModel.Sample) => Oracle.World) q70 q72 → Transfer.Tr q71.stage (Transfer.Prog.readProp
            ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun
            (ρ : (_ : Unit) × ℝ) => ℝ) q7 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q7 Transfer.Prog.empty |ieval (Oracle.blend μ r) q70|) q66)) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ)
            (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |FMeasure.eval (q64 (q67.run (q71.run i))) fun (i_1 : q2 (q12.run (q61.run (q63.run (q67.run
            (q71.run i)))))) => q13 (q61.run (q63.run (q67.run (q71.run i)))) i_1 (q72 i)|) (q68 (q71.run i)))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
            (ρ : Unit) => ℝ) () |FMeasure.eval (q64 (q67.run (q71.run i))) fun (i_1 : q2 (q12.run (q61.run (q63.run (q67.run (q71.run i)))))) => q13 (q61.run (q63.run (q67.run (q71.run i)))) i_1 (q72 i)|) (q68 (q71.run i))) : ℝ)) := (fun
          (q70 : Obj.El Oracle.Worlds) (q71 : Reidx q67.stage) (q72 : ShelfModel.Sample → Oracle.World) (q73 : Rep q71.stage q70 q72) => let q74 := (ieval (Oracle.blend μ r) q70 :);
          have q75 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q74 :); have q83 := (fun (q76 : ShelfModel.Stage) => have q81 := (fun (q77 : ShelfModel.Sample → ℝ) (q78 : Rep q76 q74 q77) =>
          have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q74 _ q77 (@Transfer.Prog.models_empty q76) q78 :); have q80 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q7 _ q79 (@Transfer.tr_std q76 Type ℝ) :);
          (Transfer.doneBase q76 _ q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 Type ℝ) q81 :) :); have q84 := (@ieval._proof_1 Oracle.Worlds q7 (Oracle.blend μ r) q70 :); have q86 := (Transfer.Prog.models_push _
          (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q12.run (q61.run (q63.run (q67.run (q71.run i)))))) (@Transfer.Prog.models_empty q71.stage) (Rep.reidx q85 q71) :); have q87 := (Transfer.Prog.models_push _
          (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q64 (q67.run (q71.run i))) q86 (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ q64 q65 q67) q71) :); have q88 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _
          (@Rep.reidx _ _ _ r q13 q14 q61) q63) q67) q71 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Oracle.World → ℝ) (Arr I Oracle.Read) _ r _ (fun i => q13 (q61.run (q63.run (q67.run (q71.run i))))) q87 q88 :);
          have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@Oracle.blend._proof_1 I μ r) _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q71.stage)
          (@Transfer.tr_std q71.stage Type Oracle.World) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q7 _ (fun i => ℝ) q91 (@Transfer.tr_std q71.stage Type ℝ) :); have q93 := (@Transfer.Prog.models_push q71.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q7) q47 (Oracle.blend μ r) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => (q64 (q67.run (q71.run i))).eval fun i_1 => q13 (q61.run (q63.run
          (q67.run (q71.run i)))) i_1 w) q92 q90 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q70 _ q72 q93 q73 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q74 _ (fun i => (q64 (q67.run
          (q71.run i))).eval fun i_1 => q13 (q61.run (q63.run (q67.run (q71.run i)))) i_1 (q72 i)) (@Transfer.Prog.models_empty q71.stage) (Transfer.Prog.rep_read _ _ _ _ _ q84 _ q94) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q83) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (|q74|) _ (fun i => |(q64 (q67.run (q71.run i))).eval fun i_1 => q13 (q61.run (q63.run (q67.run (q71.run i)))) i_1 (q72 i)|)
          (@Transfer.Prog.models_empty q71.stage) (Transfer.rep_rewrite _ _ _ q75 _ _ q96) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q66 _ (fun i => q68 (q71.run i)) q97 (Rep.reidx q69 q71) :);
          (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q98 :) :); (@Transfer.tr_all q67.stage Oracle.Worlds (fun i => Oracle.World) (fun w => |ieval (Oracle.blend μ r) w| ≤ q66) (fun i w => |(q64 (q67.run i)).eval fun i_1 => q13
          (q61.run (q63.run (q67.run i))) i_1 w| ≤ q68 i) (@Transfer.tr_std q67.stage Type Oracle.World) q100 :) :); have q103 := (Transfer.tr_ex _ _ (fun b => ∀ (w : Obj.El Oracle.Worlds), |ieval (Oracle.blend μ r) w| ≤ b) (fun i b =>
          ∀ (w : Oracle.World), |(q64 i).eval fun i_1 => q13 (q61.run (q63.run i)) i_1 w| ≤ b) (@Transfer.tr_std q63.stage Type ℝ) q102 :); have q105 := (fun (q104 : ShelfModel.Sample) => q0 _ (q62 (q63.run q104)) (q64 q104) :);
          have q106 := (Transfer.finish (Oracle.Bounded (Oracle.blend μ r)) _ q103 q105 :); (Transfer.doneBase q63.stage _ q106 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q12) q61))) q107 :) :); (Transfer.dischargeProof _ _ _ allB _ q60 q109 :) :); (Transfer.discharge _ _
          (Arr I Oracle.Read) _ _ q11 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q112 :)
        exact Transfer.doneClose _ _ q114); rename_i qc1 qc0; clear I reads_blend μ qc1 qc0 r f h allB; intro I r allB μ)
    choose b hb using allB
    refine ⟨μ.eval b, fun w => abs_le.mpr ⟨?_,μ.mono fun i => (abs_le.mp (hb i w)).2⟩⟩
    rw [← μ.eval_neg]
    exact μ.mono fun i => (abs_le.mp (hb i w)).1
  · rw [Oracle.Observer.eval_blend]
    exact reval_approx μ (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Oracle.Observer.legal_eval ω J) (Plot.app (legal_ieval_const r J) ‹Plot x›)) fun i => (h i).approx

def sumRead [HFinite I] (r : I ⟶ᵢ Oracle.Read) :=
  Oracle.blend (HMeasure.count (HFinset.univ I)) r

theorem reads_sum [HFinite I] [z.G.Small I]
    (r : I ⟶ᵢ Oracle.Read) {f : I → z.G.R} (h : ∀ i, Reads z ω (r i) (f i)) :
    Reads z ω (sumRead r) (Scale.sum f) :=
  reads_blend _ r h

/-- Plots via plots of readers. -/
theorem plot_reads {P : Probe} {r : P → Oracle.Read} {f : P → z.G.R}
    (hr : Plot r) (h : ∀ i, Reads z ω (r i) (f i)) : Plot f := by
  have m i := (h i).mod
  have : f = fun i => z.G.res' (ω.eval (r i)) (m i) := funext fun i => (h i).score_eq.symm
  rw [this]
  exact Plot.app (Plot.app (Scale.legal_res' P) (Plot.app (Oracle.Observer.legal_eval ω P) hr))
          (plot_proof fun i => m i)
