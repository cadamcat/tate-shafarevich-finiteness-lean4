-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum
public import OAI.NumberTheory.RankCircuits.NSA.Extrema
public import OAI.NumberTheory.RankCircuits.Cash.NSA

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {g G : Scale} {a b : ℝˢ}

set_option maxHeartbeats 4000000 in
/-- Telescoping legal interval inequalities through precision g.

To show an inequality on a ≤ b through g (f ≤ 0), show the discrepancy f is
subadditive under concatenation and with arbitrarily small local slope. -/
theorem telescope_interval {f : ℝˢ → ℝˢ → G.R} (hG : g ≤ G) (hab : a ≤ b) (hb : g.Mod (b-a))
    (add : ∀ x y : ℝˢ, a ≤ x → x ≤ y → y ≤ b →
      (f a y).val ≤ₐ[g.v] (f a x).val + (f x y).val)
    (small : ∀ ε : ℝˢ, 0 < ε → ε ≤ 1 → g.Mod ε⁻¹ →
      ∃ δ : ℝˢ, 0 < δ ∧ δ ≤ 1 ∧ g.Mod δ⁻¹ ∧
        ∀ x y : ℝˢ, a ≤ x → x ≤ y → y ≤ b → y - x ≤ δ →
          (f x y).val ≤ₐ[g.v] ε * δ)
    (lf : Legal (f a)) :
    (f a b).val ≤ₐ[g.v] 0 := by
  by_contra bad
  have pos : 0 < (f a b).val := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                    let q4 := Scale.R.val (f a b) - 0
                                    let q5 := Tropic.Step.zero q3
                                    let q6 := max q4 0
                                    let q7 := Tropic.Op.sub q3 q6 q5
                                    let q8 : (Tropic.Basis q3) := { base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => q5) fun h => Scale.R.val (f a b))) (Tropic.fork q3 3 (fun h =>
                                      Tropic.Op.sub q3 q6 q4) (Tropic.fork q3 4 (fun h => q6) fun h => q7)) }
                                    have q9 := Tropic.spot_intro q3 q8 3 (Tropic.Op.sub q3 q6 q4) 15 rfl rfl
                                    have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 0 q4 15 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q6 15 rfl rfl) (Tropic.Op.subRow q3 q6 q4)
                                    have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 5 q7 15 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q6 15 rfl rfl) (Tropic.Op.subRow q3 q6 q5)
                                    have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                    have q13 := Tropic.spot_intro q3 q8 2 (Scale.R.val (f a b)) 15 rfl rfl
                                    have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 0 q4 15 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q5 15 rfl rfl) _ _ q13 (Tropic.Op.subRow q3 (Scale.R.val (f a b)) q5)
                                    have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q12
                                    have q16 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q5)
                                    have q17 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 1 q5 15 rfl rfl) q16
                                    have q18 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q17 2
                                    have q19 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q15) _ q18
                                    let q26 := Tropic.Step.one q3
                                    have q28 := fun (q25 : ¬Tropic.Cmp q3 (Scale.v g) q26 q6) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q6) (@Iff.refl _) bad (@Iff.mpr _ _ (@Iff.refl _) q25)
                                    have q31 := fun (q29 : Tropic.Good q3 false false q26) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q29)
                                    have q32 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q31
                                    have q33 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q3 q8 1 q5 15 rfl rfl) rfl
                                    have q37 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                      (Nat.pow 15 4)) 1))) 15 rfl rfl
                                    have q39 := fun (q24 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q6 q7) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q8 5 q7 15 rfl rfl) q24 :);
                                      have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q33 (Tropic.Pack.spot (Nat.pow 15 5)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q8 _ q6 _
                                      (Tropic.Lin.rzNeg _ _ _ q11)) _ q35 :); (Tropic.Lin.finish q3 q8 false q6 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q3 q8 4 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 5)))) q36 0 q37 q32 :)
                                    have q41 := fun (q23 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q6 q4)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q32 (Tropic.Op.maxComp q3 q4 q5 q23)
                                    have q42 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q41)
                                    have q47 := fun (q44 : Tropic.Good q3 true true q7) => have q45 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q3 q4 q5) q44 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q32 q45 :)
                                    have q49 := fun (q1 : ¬0 < Scale.R.val (f a b)) => have q21 := (fun (q20 : ¬Tropic.Good q3 true true (Scale.R.val (f a b))) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 q5 _) q20) :);
                                      have q22 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q13 (Classical.byContradiction q21) :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q22 (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q42) :);
                                      (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro _ _ 5 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q43) 0 (@Tropic.checked q3 q8 _ 15 rfl rfl) q47 :)
                                    exact Classical.byContradiction q49)
  let ε := min 1 ((f a b).val / (4 + 2*(b-a)))
  have p : 0 < ε := by unfold ε; (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := fixed ℝ
                                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                  have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q5 := 4 + 2 * (b - a)
                                  let q6 := Scale.R.val (f a b) / q5
                                  let q7 := min 1 q6
                                  have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q10 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q9 }
                                  let q11 := min 1 q6
                                  let q12 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                  have q13 := @Cash.Proof.cLeaf (Obj.El q2) q10 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q10 q7) q13
                                  let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                  have q16 := @Cash.Proof.aj (Obj.El q2) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q15
                                  have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q10) q14 q16
                                  have q19 := fun (q8 : q11 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q8
                                  have q21 := @Cash.Rules.div_rule (Obj.El q2) q10 (Scale.R.val (f a b)) q5
                                  have q22 := @Cash.Proof.normAtom (Obj.El q2) q10 (Scale.R.val (f a b))
                                  let q23 := q5⁻¹
                                  let q24 := Cash.Proof.pre q23 1 Cash.Proof.eps
                                  have q25 := Cash.Proof.preL (Scale.R.val (f a b)) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q10 q24)
                                  have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 (@Eq.refl Bool true)
                                  have q27 := Cash.Proof.normMul _ _ _ _ _ q22 (@Cash.Proof.normAtom (Obj.El q2) q10 q23) q26
                                  have q28 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q21 q27) q14 (@Cash.Proof.aj _ _ _ q15)
                                  have q30 := fun (q20 : q11 = q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q28 q20
                                  have q31 := And.right (@Cash.Rules.min_rule (Obj.El q2) q10 1 q6)
                                  have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q10 Cash.Proof.eps) rfl
                                  have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q10 q12) (@Eq.refl Bool true)
                                  let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                  have q36 := @Cash.Proof.aj (Obj.El q2) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q35
                                  have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q10) q14 (@Cash.Proof.azl (Obj.El q2) q10 q15)
                                  have q41 := @Cash.Proof.cLeaf (Obj.El q2) q10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q42 := Cash.Proof.both _ _ _ _ _ _ _ q41 q13 (@Cash.Proof.azl (Obj.El q2) q10 Cash.Proof.z)
                                  let q46 := Cash.Proof.pre (Scale.R.val (f a b)) 1 q24
                                  have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q10 q46) (@Eq.refl Bool true)
                                  have q48 := @Cash.Proof.aj (Obj.El q2) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q46) q35
                                  have q52 := fun (q50 : 0 < q23) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q23 _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q10 q23) (@Cash.Proof.normNeg _ _ _ _ _
                                    (@Cash.Proof.normZero (Obj.El q2) q10) (@Cash.Proof.azl (Obj.El q2) q10 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q50
                                  let q54 := Cash.Proof.pre a 1 Cash.Proof.eps
                                  have q55 := @Cash.Proof.cLeaf (Obj.El q2) q10 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q10 a) q55
                                  let q57 := Cash.Proof.pre b 1 Cash.Proof.eps
                                  have q58 := @Cash.Proof.ajs (Obj.El q2) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) (Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
                                  have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q10 b) q56 q58
                                  have q60 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q10 q54) rfl
                                  have q61 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q10 q57) rfl
                                  let q62 := Cash.Proof.leaf ⟨0, 2, 0⟩ q54
                                  have q63 := @Cash.Proof.aj (Obj.El q2) q10 q62 (Cash.Proof.leaf ⟨2, 0, 0⟩ q57)
                                  have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q10 2) q59 (Cash.Proof.mulR _ _ _ _ _ _ q60 q61 q63)
                                  have q65 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q10 4) q64 (@Cash.Proof.right0 _ _ q62 _ _ _ _ (@Cash.Proof.aj _ _ _ q62) (@Cash.Proof.aj _ _ _ _))
                                  have q66 := @Cash.Proof.cLeaf (Obj.El q2) q10 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                  have q67 := @Cash.Proof.cLeaf (Obj.El q2) q10 q54 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q68 := Cash.Proof.both _ _ _ _ _ _ _ q66 q67 (@Cash.Proof.azl (Obj.El q2) q10 Cash.Proof.z)
                                  have q69 := @Cash.Proof.cLeaf (Obj.El q2) q10 q57 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                  have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.azl (Obj.El q2) q10 Cash.Proof.z)
                                  have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q10) (Cash.Proof.normNeg _ _ _ q65 q70) (@Cash.Proof.azl _ _ _)
                                  have q73 := fun (q53 : q5 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q71 q53
                                  have q74 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q10 q5)
                                  have q76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 hab
                                  have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q10 q54) rfl
                                  have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q10 q57) rfl
                                  have q79 := @Cash.Proof.aj (Obj.El q2) q10 (Cash.Proof.leaf ⟨0, 1, 1⟩ q54) (Cash.Proof.leaf ⟨1, 0, 1⟩ q57)
                                  have q80 := Cash.Proof.hmul _ _ _ _ _ q76 (@Cash.Proof.hpos (Obj.El q2) q10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q79)
                                  have q81 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos (Obj.El q2) q10 (⟨1, 0, 0⟩) rfl) q80 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                  have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q10 q57) rfl
                                  have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q10 Cash.Proof.eps) rfl
                                  have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q10 q54) rfl
                                  have q85 := @Cash.Proof.aj (Obj.El q2) q10 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q62
                                  have q86 := @Cash.Proof.aj (Obj.El q2) q10 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q62) (Cash.Proof.leaf ⟨2, 0, 0⟩ q57)
                                  have q87 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q83 q84 q85) q82 q86
                                  have q88 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q81 (@Cash.Proof.hpos (Obj.El q2) q10 (⟨4, 0, 0⟩) rfl) q87
                                  have q90 := fun (q75 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q54)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q57))) =>
                                    have q89 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q75 q88 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ q62 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true))
                                    (@Cash.Proof.cLeaf _ _ q54 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El q2) q10 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ q57 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
                                    (Obj.El q2) q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q89 :)
                                  have q91 := Or.resolve_right (Or.imp q52 q73 (And.left (And.right q74))) q90
                                  have q92 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q22 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q10) (@Cash.Proof.azl
                                    (Obj.El q2) q10 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) pos
                                  have q95 := fun (q1 : ¬0 < q7) => have q39 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 (Cash.Proof.negLT _ _ _ q1) :); have q40 := (@Cash.Proof.hadd
                                    (Obj.El q2) _ Cash.Proof.Kind.gt Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q15 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q15) (@Cash.Proof.hpos (Obj.El q2) q10
                                    (⟨1, 0, 0⟩) rfl) q39 q16 :); have q44 := (fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q15)) => have q37 := (Cash.Proof.heqMul _ _ _ q32
                                    (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q36) :); have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q40 q42 :); (Cash.Proof.hfalse q43 :) :); have q45 := (Or.resolve_left (Or.imp q19 q30
                                    (And.right q31)) q44 :); have q49 := (Cash.Proof.heqMul _ _ _ q45 (Cash.Proof.mulL _ _ _ _ _ _ q47 q34 q48) :); have q93 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
                                    (Cash.Proof.hmul _ _ _ _ _ q92 q91 q26) q39 (@Cash.Proof.aj _ _ _ q15) :); have q94 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q93 (@Cash.Proof.both _ _ _ q35 _ q15 _ _ _
                                    (@Cash.Proof.cLeaf _ _ q46 _ _ (@Eq.refl Bool true)) q13 (@Cash.Proof.azl (Obj.El q2) q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q94 :)
                                  exact Classical.byContradiction q95)
  have q : ε ≤ 1 := min_le_left _ _
  have eq : 4*ε + 2*ε*(b-a) ≤ (f a b).val := by unfold ε; (set_option backward.isDefEq.respectTransparency false in
                                                           let qq2 := fixed ℝ
                                                           have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                           let qq4 := Scale.R.val (f a b)
                                                           have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let qq6 := 4 + 2 * (b - a)
                                                           let qq7 := qq4 / qq6
                                                           let qq8 := min 1 qq7
                                                           have qq9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let qq10 : (Cash.Proof.Setup (Obj.El qq2)) := { f := instFieldHy, o := instLinearOrderHy, h := qq9 }
                                                           let qq11 := Cash.Proof.pre b 1 Cash.Proof.eps
                                                           have qq12 := Cash.Proof.preL qq8 _ _ _ 1 (@Cash.Proof.epsL (Obj.El qq2) qq10 qq11)
                                                           have qq13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq12 rfl
                                                           let qq14 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                           have qq15 := Cash.Proof.preL qq8 _ _ _ 1 (@Cash.Proof.epsL (Obj.El qq2) qq10 qq14)
                                                           have qq16 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) qq15 rfl
                                                           let qq17 := Cash.Proof.pre qq8 1 qq11
                                                           let qq18 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq17
                                                           let qq19 := Cash.Proof.pre qq8 1 qq14
                                                           let qq20 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq19
                                                           have qq21 := @Cash.Proof.mulR _ qq10 _ _ _ _ _ _ qq13 qq16 (@Cash.Proof.aj (Obj.El qq2) qq10 qq18 qq20)
                                                           have qq22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul _ _ _ qq8 _ _ _ (@Cash.Proof.normNat _ _ 2) (@Cash.Proof.normAtom _ _ qq8) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _
                                                             (@Cash.Proof.epsL _ _ _) rfl)) (@Cash.Proof.normSub _ _ b a _ _ _ (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.normNeg _ _ a _ _ (@Cash.Proof.normAtom _ _ a)
                                                             (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) qq21
                                                           let qq23 := Cash.Proof.pre qq8 1 Cash.Proof.eps
                                                           have qq24 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq10 qq23) (@Eq.refl Bool true)
                                                           have qq25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Obj.El qq2) qq10 4) (@Cash.Proof.normAtom (Obj.El qq2) qq10 qq8) qq24
                                                           let qq26 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq23
                                                           let qq27 := Cash.Proof.node qq18 qq26
                                                           have qq28 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Obj.El qq2) qq10 qq26 qq18) (@Cash.Proof.aj (Obj.El qq2) qq10 qq27 qq20)
                                                           let qq29 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                                                           have qq30 := @Cash.Proof.cLeaf (Obj.El qq2) qq10 qq29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have qq31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq10 qq4) qq30
                                                           have qq32 := @Cash.Proof.aj (Obj.El qq2) qq10 qq20 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq29)
                                                           have qq33 := @Cash.Proof.aj (Obj.El qq2) qq10 qq27 (Cash.Proof.node qq20 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq29))
                                                           have qq34 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq25 qq22 qq28) qq31 (Cash.Proof.left1 _ _ _ _ _ qq32 qq33)
                                                           have qq37 := @Cash.Proof.cLeaf (Obj.El qq2) qq10 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have qq38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq10 a) qq37
                                                           have qq39 := @Cash.Proof.aj (Obj.El qq2) qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq11) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)
                                                           have qq40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq10 b) qq38 qq39
                                                           have qq41 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq10 qq11) rfl
                                                           have qq42 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq10 qq14) rfl
                                                           let qq43 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq11
                                                           have qq44 := @Cash.Proof.aj (Obj.El qq2) qq10 qq43 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq14)
                                                           have qq45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Obj.El qq2) qq10 2) qq40 (Cash.Proof.mulR _ _ _ _ _ _ qq41 qq42 qq44)
                                                           have qq46 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat (Obj.El qq2) qq10 4) qq45 (@Cash.Proof.right0 _ _ qq43 _ _ _ _ (@Cash.Proof.aj _ _ _ qq43) (@Cash.Proof.aj _ _ _ _))
                                                           have qq47 := @Cash.Proof.cLeaf (Obj.El qq2) qq10 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                           have qq48 := @Cash.Proof.cLeaf (Obj.El qq2) qq10 qq11 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                           have qq49 := Cash.Proof.both _ _ _ _ _ _ _ qq47 qq48 (@Cash.Proof.azl (Obj.El qq2) qq10 Cash.Proof.z)
                                                           have qq50 := @Cash.Proof.cLeaf (Obj.El qq2) qq10 qq14 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                           have qq51 := Cash.Proof.both _ _ _ _ _ _ _ qq49 qq50 (@Cash.Proof.azl (Obj.El qq2) qq10 Cash.Proof.z)
                                                           have qq52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El qq2) qq10) (Cash.Proof.normNeg _ _ _ qq46 qq51) (@Cash.Proof.azl _ _ _)
                                                           have qq54 := fun (qq36 : qq6 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq52 qq36
                                                           let qq56 := qq6⁻¹
                                                           let qq57 := Cash.Proof.pre qq56 1 Cash.Proof.eps
                                                           have qq58 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq10 qq57) (@Eq.refl Bool true)
                                                           have qq59 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Obj.El qq2) qq10 qq57)
                                                           have qq60 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq59 rfl
                                                           let qq61 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq57
                                                           let qq62 := Cash.Proof.pre b 1 qq57
                                                           let qq63 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq62
                                                           have qq64 := Cash.Proof.mulL _ _ _ _ _ _ qq58 qq60 (@Cash.Proof.ajs (Obj.El qq2) qq10 qq61 qq63)
                                                           have qq65 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Obj.El qq2) qq10 qq57)
                                                           have qq66 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq65 rfl
                                                           let qq67 := Cash.Proof.pre a 1 qq57
                                                           have qq68 := @Cash.Proof.ajs (Obj.El qq2) qq10 (Cash.Proof.node qq63 qq61) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq67)
                                                           have qq69 := Cash.Proof.normMul _ _ _ _ _ qq46 (@Cash.Proof.normAtom (Obj.El qq2) qq10 qq56) (Cash.Proof.mulL _ _ _ _ _ _ qq64 qq66 qq68)
                                                           have qq70 := @Cash.Proof.cLeaf (Obj.El qq2) qq10 qq67 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                           have qq71 := @Cash.Proof.cLeaf (Obj.El qq2) qq10 qq62 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                           have qq72 := @Cash.Proof.cLeaf (Obj.El qq2) qq10 qq57 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                           have qq73 := @Cash.Proof.both (Obj.El qq2) _ qq63 qq61 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq62) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq57) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq71 qq72
                                                             (@Cash.Proof.azl (Obj.El qq2) qq10 Cash.Proof.z)
                                                           have qq74 := Cash.Proof.both _ _ _ _ _ _ _ qq70 qq73 (@Cash.Proof.azl (Obj.El qq2) qq10 Cash.Proof.z)
                                                           have qq75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El qq2) qq10) (Cash.Proof.normNeg _ _ _ qq69 qq74) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _)
                                                             (@Cash.Proof.aj _ _ _ _))
                                                           have qq77 := fun (qq55 : qq6 * qq56 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq75 qq55
                                                           have qq78 := And.right (@Cash.Rules.inv_rule (Obj.El qq2) qq10 qq6)
                                                           have qq79 := Or.imp qq54 qq77 (And.right (And.right (And.right qq78)))
                                                           have qq81 := @Cash.Proof.hpos (Obj.El qq2) qq10 (⟨1, 0, 0⟩) rfl
                                                           have qq82 := @Cash.Proof.hpos (Obj.El qq2) qq10 (⟨1, 0, 1⟩) rfl
                                                           have qq83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq40 hab
                                                           have qq84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El qq2) qq10 qq11) rfl
                                                           have qq85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El qq2) qq10 qq14) rfl
                                                           have qq86 := @Cash.Proof.aj (Obj.El qq2) qq10 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq11) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq14)
                                                           have qq87 := Cash.Proof.hmul _ _ _ _ _ qq83 qq82 (Cash.Proof.mulL _ _ _ _ _ _ qq84 qq85 qq86)
                                                           have qq88 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq81 qq87 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                           have qq89 := @Cash.Proof.hpos (Obj.El qq2) qq10 (⟨4, 0, 0⟩) rfl
                                                           have qq90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq10 qq14) rfl
                                                           have qq91 := @Cash.Proof.epsL (Obj.El qq2) qq10 Cash.Proof.eps
                                                           have qq92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) qq91 rfl
                                                           have qq93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq10 qq11) rfl
                                                           have qq94 := @Cash.Proof.aj (Obj.El qq2) qq10 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) qq43
                                                           have qq95 := @Cash.Proof.aj (Obj.El qq2) qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) qq43) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq14)
                                                           have qq96 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq92 qq93 qq94) qq90 qq95
                                                           have qq97 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq88 qq89 qq96
                                                           have qq99 := fun (qq80 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq11))
                                                             (Cash.Proof.leaf ⟨2, 0, 0⟩ qq14))) => have qq98 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq80 qq97 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ qq43 _ _ _
                                                             (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ qq11 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El qq2) qq10 Cash.Proof.z))
                                                             (@Cash.Proof.cLeaf _ _ qq14 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El qq2) qq10 Cash.Proof.z)) :); (Cash.Proof.hfalse qq98 :)
                                                           have qq100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq10 qq29) rfl
                                                           have qq101 := @Cash.Proof.preR (Obj.El qq2) _ qq4 qq67 Cash.Proof.eps qq67 1 (@Cash.Proof.epsR (Obj.El qq2) qq10 qq67)
                                                           have qq102 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq101 (@Eq.refl Bool true)
                                                           let qq103 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq29
                                                           let qq104 := Cash.Proof.pre qq4 1 qq67
                                                           have qq105 := @Cash.Proof.ajs (Obj.El qq2) qq10 qq103 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq104)
                                                           have qq106 := @Cash.Proof.preR (Obj.El qq2) _ qq4 qq62 Cash.Proof.eps qq62 1 (@Cash.Proof.epsR (Obj.El qq2) qq10 qq62)
                                                           have qq107 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq106 (@Eq.refl Bool true)
                                                           have qq108 := @Cash.Proof.preR (Obj.El qq2) _ qq4 qq57 Cash.Proof.eps qq57 1 (@Cash.Proof.epsR (Obj.El qq2) qq10 qq57)
                                                           have qq109 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) qq108 (@Eq.refl Bool true)
                                                           let qq110 := Cash.Proof.pre qq4 1 qq62
                                                           let qq111 := Cash.Proof.pre qq4 1 qq57
                                                           have qq112 := @Cash.Proof.aj (Obj.El qq2) qq10 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq110) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq111)
                                                           have qq113 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq100 qq102 qq105) (Cash.Proof.mulL _ _ _ _ _ _ qq107 qq109 qq112) (@Cash.Proof.ajs _ _ _ _)
                                                           have qq114 := Cash.Proof.heqMul _ _ _ (Or.resolve_left qq79 qq99) qq113
                                                           have qq115 := Cash.Proof.preL qq4 _ _ _ 1 (@Cash.Proof.epsL (Obj.El qq2) qq10 qq57)
                                                           have qq116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq115 (@Eq.refl Bool true)
                                                           let qq117 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq111
                                                           have qq118 := @Cash.Proof.normMul (Obj.El qq2) _ qq4 qq56 qq103 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq57) qq117 (@Cash.Proof.normAtom (Obj.El qq2) qq10 qq4) (@Cash.Proof.normAtom
                                                             (Obj.El qq2) qq10 qq56) qq116
                                                           have qq119 := Eq.trans (@Cash.Rules.div_rule (Obj.El qq2) qq10 qq4 qq6) qq118
                                                           have qq120 := @Cash.Proof.cLeaf (Obj.El qq2) qq10 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           let qq121 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq23
                                                           have qq122 := @Cash.Proof.normNeg (Obj.El qq2) _ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq23) qq121 (@Cash.Proof.normAtom (Obj.El qq2) qq10 qq8) qq120
                                                           have qq123 := Cash.Proof.normSub _ _ _ _ _ qq119 qq122 (@Cash.Proof.ajs (Obj.El qq2) qq10 qq117 qq121)
                                                           have qq124 := @And.right (min 1 qq7 ≤ 1) (min 1 qq7 ≤ qq7 ∧ (min 1 qq7 = 1 ∨ min 1 qq7 = qq7)) (@Cash.Rules.min_rule (Obj.El qq2) qq10 1 qq7)
                                                           have qq125 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq123 (And.left qq124)
                                                           have qq126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq12 rfl
                                                           have qq127 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR (Obj.El qq2) qq10 qq57)
                                                           have qq128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL qq4 _ _ _ 1 qq127) (@Eq.refl Bool true)
                                                           let qq129 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq17
                                                           let qq130 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq110
                                                           have qq131 := Cash.Proof.mulL _ _ _ _ _ _ qq126 qq128 (@Cash.Proof.aj (Obj.El qq2) qq10 qq129 qq130)
                                                           have qq132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq10 qq23) (@Eq.refl Bool true)
                                                           have qq133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq10 qq111) (@Eq.refl Bool true)
                                                           have qq134 := @Cash.Proof.mulL (Obj.El qq2) _ qq121 qq117 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq121 qq117 (Cash.Proof.node qq121 qq117) qq132 qq133 (@Cash.Proof.aj
                                                             (Obj.El qq2) qq10 qq121 qq117)
                                                           have qq135 := @Cash.Proof.ajs (Obj.El qq2) qq10 (Cash.Proof.node qq121 qq117) (Cash.Proof.node qq129 qq130)
                                                           have qq136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) qq15 rfl
                                                           have qq137 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR (Obj.El qq2) qq10 qq57)
                                                           have qq138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL qq4 _ _ _ 1 qq137) (@Eq.refl Bool true)
                                                           have qq139 := @Cash.Proof.ajs (Obj.El qq2) qq10 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq19) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq104)
                                                           have qq140 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq134 qq131 qq135) (Cash.Proof.mulL _ _ _ _ _ _ qq136 qq138 qq139) (@Cash.Proof.aj _ _ _ _)
                                                           have qq141 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ qq125 qq88 qq140
                                                           have qq142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq10 qq17) (@Eq.refl Bool true)
                                                           have qq143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq10 qq110) (@Eq.refl Bool true)
                                                           let qq144 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq17
                                                           let qq145 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq110
                                                           have qq146 := Cash.Proof.mulL _ _ _ _ _ _ qq142 qq143 (@Cash.Proof.aj (Obj.El qq2) qq10 qq144 qq145)
                                                           have qq147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq10 qq23) rfl
                                                           have qq148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq10 qq111) rfl
                                                           let qq149 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq23
                                                           let qq150 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq111
                                                           have qq151 := Cash.Proof.mulL _ _ _ _ _ _ qq147 qq148 (@Cash.Proof.aj (Obj.El qq2) qq10 qq149 qq150)
                                                           let qq152 := Cash.Proof.node qq144 qq145
                                                           let qq153 := Cash.Proof.node qq149 qq150
                                                           have qq154 := Cash.Proof.mulL _ _ _ _ _ _ qq146 qq151 (@Cash.Proof.aj (Obj.El qq2) qq10 qq152 qq153)
                                                           have qq155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq10 qq104) (@Eq.refl Bool true)
                                                           have qq156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq10 qq19) (@Eq.refl Bool true)
                                                           let qq157 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq104
                                                           let qq158 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq19
                                                           have qq159 := Cash.Proof.mulL _ _ _ _ _ _ qq155 qq156 (@Cash.Proof.aj (Obj.El qq2) qq10 qq157 qq158)
                                                           have qq160 := @Cash.Proof.aj (Obj.El qq2) qq10 (Cash.Proof.node qq152 qq153) (Cash.Proof.node qq157 qq158)
                                                           have qq161 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq141 qq89 (Cash.Proof.mulL _ _ _ _ _ _ qq154 qq159 qq160)
                                                           have qq162 := @Cash.Proof.cLeaf (Obj.El qq2) qq10 qq110 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                           have qq163 := @Cash.Proof.right1 (Obj.El qq2) _ qq144 qq145 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq110) Cash.Proof.z qq144 qq162 (@Cash.Proof.azr (Obj.El qq2) qq10 qq144)
                                                           have qq164 := @Cash.Proof.cLeaf (Obj.El qq2) qq10 qq111 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                           have qq165 := @Cash.Proof.right1 (Obj.El qq2) _ qq149 qq150 (Cash.Proof.leaf ⟨0, 4, 0⟩ qq111) Cash.Proof.z qq149 qq164 (@Cash.Proof.azr (Obj.El qq2) qq10 qq149)
                                                           have qq166 := Cash.Proof.both _ _ _ _ _ _ _ qq163 qq165 (@Cash.Proof.aj (Obj.El qq2) qq10 qq144 qq149)
                                                           have qq167 := @Cash.Proof.cLeaf (Obj.El qq2) qq10 qq104 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                           have qq168 := @Cash.Proof.right0 (Obj.El qq2) _ qq157 qq158 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq104) Cash.Proof.z qq158 qq167 (@Cash.Proof.azl (Obj.El qq2) qq10 qq158)
                                                           have qq169 := Cash.Proof.left0 _ _ _ _ _ qq168 (@Cash.Proof.aj (Obj.El qq2) qq10 qq158 qq103)
                                                           have qq170 := @Cash.Proof.aj (Obj.El qq2) qq10 (Cash.Proof.node qq144 qq149) (Cash.Proof.node qq158 qq103)
                                                           have qq171 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq114 qq161 (Cash.Proof.both _ _ _ _ _ _ _ qq166 qq169 qq170)
                                                           have qq173 := fun (qq1 : ¬4 * qq8 + 2 * qq8 * (b - a) ≤ qq4) => have qq35 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq34 (@Cash.Proof.negLE _ _ _ qq4 qq1) :);
                                                             have qq172 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq35 qq171 (@Cash.Proof.both _ _ qq27 _ _ _ _ _ _ (@Cash.Proof.both _ _ qq18 qq26 qq144 qq149 _ _ _
                                                             (@Cash.Proof.cLeaf _ _ qq17 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ qq23 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El qq2) qq10 Cash.Proof.z))
                                                             (@Cash.Proof.both _ _ qq20 _ qq158 qq103 _ _ _ (@Cash.Proof.cLeaf _ _ qq19 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ qq29 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
                                                             (Obj.El qq2) qq10 Cash.Proof.z)) (@Cash.Proof.azl (Obj.El qq2) qq10 Cash.Proof.z)) :); (Cash.Proof.hfalse qq172 :)
                                                           exact Classical.byContradiction qq173)
  have em : g.Mod ε⁻¹ := by unfold ε; (set_option backward.isDefEq.respectTransparency false in
                                       let qq2 := Scale.R.val (f a b)
                                       have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                       have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let qq5 := b - a
                                       let qq6 := 4 + 2 * qq5
                                       let qq7 := qq2 / qq6
                                       let qq8 := min 1 qq7
                                       let qq9 := qq8⁻¹
                                       have qq10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let qq11 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq10 }
                                       have qq12 := Tropic.Op.scaleMul qq11 2 ε (2 * ε) 1 2 rfl (Tropic.Op.castRow qq11 2)
                                       let qq13 := qq2 - 0
                                       let qq14 := Tropic.Step.zero qq11
                                       let qq15 := max qq13 0
                                       let qq16 := Tropic.Op.sub qq11 qq15 qq13
                                       let qq17 := Tropic.Step.one qq11
                                       let qq18 := Tropic.Op.inv qq11 qq6
                                       let qq19 : (Tropic.Basis qq11) := { base := 31, env := Tropic.fork qq11 12 (Tropic.fork qq11 5 (Tropic.fork qq11 2 (Tropic.fork qq11 0 (fun h => 2 * ε) (Tropic.fork qq11 1 (fun h => ε) fun h => qq5))
                                                                             (Tropic.fork qq11 3 (fun h => a) (Tropic.fork qq11 4 (fun h => b) fun h => Tropic.Op.sub qq11 a b))) (Tropic.fork qq11 8 (Tropic.fork qq11 6 (fun h => qq13)
                                                                             (Tropic.fork qq11 7 (fun h => qq14) fun h => qq2)) (Tropic.fork qq11 10 (Tropic.fork qq11 9 (fun h => qq16) fun h => qq15) (Tropic.fork qq11 11 (fun h =>
                                                                             Tropic.Op.sub qq11 qq15 qq14) fun h => 4 * ε)))) (Tropic.fork qq11 18 (Tropic.fork qq11 15 (Tropic.fork qq11 13 (fun h => 2 * ε * qq5) (Tropic.fork qq11 14
                                         (fun h => 4 * ε + 2 * ε * qq5) fun h => Tropic.Op.sub qq11 (4 * ε + 2 * ε * qq5) qq2)) (Tropic.fork qq11 16 (fun h => qq17) (Tropic.fork qq11 17 (fun h => qq9) fun h => qq6))) (Tropic.fork qq11 21
                                         (Tropic.fork qq11 19 (fun h => qq18) (Tropic.fork qq11 20 (fun h => qq7) fun h => qq8)) (Tropic.fork qq11 23 (Tropic.fork qq11 22 (fun h => 4) fun h => 2 * qq5) (Tropic.fork qq11 24 (fun h =>
                                         Tropic.Op.sub qq11 qq7 qq8) fun h => Tropic.Op.sub qq11 qq17 qq8)))) }
                                       have qq20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq11 qq19 0 (2 * ε) 31 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 1 ε 31 rfl rfl) _ _ qq12
                                       have qq23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq11 qq19 6 qq13 31 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 7 qq14 31 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 8 qq2 31 rfl rfl)
                                         (Tropic.Op.subRow qq11 qq2 qq14)
                                       have qq24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq11 qq19 _ (@Tropic.Lin.radd qq11 qq19 qq16 _ (Tropic.spot_intro qq11 qq19 9 qq16 31 rfl rfl) qq13 _
                                         (Tropic.spot_intro qq11 qq19 6 qq13 31 rfl rfl) qq15 _ (@Tropic.spot_intro qq11 qq19 10 qq15 31 rfl rfl) (@Tropic.Op.subRow qq11 qq15 qq13))) _ (@Tropic.Lin.radd qq11 qq19 _ _
                                         (@Tropic.spot_intro qq11 qq19 11 _ 31 rfl rfl) qq14 _ (Tropic.spot_intro qq11 qq19 7 qq14 31 rfl rfl) qq15 _ (@Tropic.spot_intro qq11 qq19 10 qq15 31 rfl rfl) (@Tropic.Op.subRow qq11 qq15 qq14))
                                       have qq25 := Tropic.spot_intro qq11 qq19 12 (4 * ε) 31 rfl rfl
                                       have qq26 := Tropic.Op.scaleMul qq11 4 ε (4 * ε) 1 4 rfl (Tropic.Op.castRow qq11 4)
                                       have qq27 := Tropic.Lin.rscale _ _ _ _ qq25 _ _ (Tropic.spot_intro qq11 qq19 1 ε 31 rfl rfl) _ _ qq26
                                       have qq28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq11 qq19 _ (@Tropic.Lin.radd qq11 qq19 _ _ qq25 _ _ (@Tropic.spot_intro qq11 qq19 13 _ 31 rfl rfl) _ _
                                         (@Tropic.spot_intro qq11 qq19 14 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.radd qq11 qq19 _ _ (@Tropic.spot_intro qq11 qq19 15 _ 31 rfl rfl) qq2 _ (Tropic.spot_intro qq11 qq19 8 qq2 31 rfl rfl) _ _
                                         (@Tropic.spot_intro qq11 qq19 14 _ 31 rfl rfl) (@Tropic.Op.subRow qq11 _ qq2))
                                       have qq29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq23 _ qq24) _ (Tropic.Lin.rzPlus _ _ _ qq27 _ qq28)
                                       have qq30 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) qq14)
                                       have qq31 := Tropic.Lin.ofGood _ _ _ qq16 _ _ _ (Tropic.spot_intro qq11 qq19 7 qq14 31 rfl rfl) qq30
                                       have qq32 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) qq31 2
                                       have qq34 := Tropic.Lin.rzPlus _ _ _ qq23 _ (@Tropic.Lin.rzNeg qq11 qq19 _ (@Tropic.Lin.radd qq11 qq19 qq16 _ (Tropic.spot_intro qq11 qq19 9 qq16 31 rfl rfl) qq13 _
                                         (Tropic.spot_intro qq11 qq19 6 qq13 31 rfl rfl) qq15 _ (Tropic.spot_intro qq11 qq19 10 qq15 31 rfl rfl) (@Tropic.Op.subRow qq11 qq15 qq13)))
                                       have qq35 := Tropic.Lin.ofGood _ _ false qq15 true _ _ (Tropic.spot_intro qq11 qq19 7 qq14 31 rfl rfl) rfl
                                       have qq36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq15 _ qq34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) qq35
                                       let qq38 := Tropic.Step.two qq11
                                       have qq41 := fun (qq39 : Tropic.Good qq11 false false qq2) => @Iff.mp (0 < qq2) (¬Tropic.Good qq11 true true qq2) (Tropic.Op.ltNot qq11 qq14 qq2) pos (Tropic.Step.of_zero qq11 qq2 true qq39)
                                       have qq42 := Tropic.Step.cmp_link qq11 (Scale.v G) qq2 qq17 (@Scale.R.mod G (f a b)) qq41
                                       have qq43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl)
                                       have qq45 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq11 qq19 22 4 31 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl) _ _ (Tropic.Op.castRow qq11 4)
                                       have qq46 := Tropic.spot_intro qq11 qq19 23 (2 * qq5) 31 rfl rfl
                                       have qq47 := Tropic.Op.scaleMul qq11 2 qq5 (2 * qq5) 1 2 rfl (Tropic.Op.castRow qq11 2)
                                       have qq48 := Tropic.Lin.rscale _ _ _ _ qq46 _ _ (Tropic.spot_intro qq11 qq19 2 qq5 31 rfl rfl) _ _ qq47
                                       have qq49 := Tropic.Lin.rzPlus _ _ _ qq48 _ (@Tropic.Lin.rzNeg qq11 qq19 _ (@Tropic.Lin.radd qq11 qq19 _ _ (Tropic.spot_intro qq11 qq19 22 4 31 rfl rfl) _ _ qq46 qq6 _
                                         (Tropic.spot_intro qq11 qq19 18 qq6 31 rfl rfl) rfl))
                                       have qq50 := Tropic.Lin.ofZero _ _ true qq17 _ (Tropic.Lin.rzPlus _ _ _ qq45 _ qq49)
                                       have qq53 := Tropic.Lin.ofZero _ _ true qq5 _ (@Tropic.Lin.rzPlus qq11 qq19 _ (@Tropic.Lin.radd qq11 qq19 qq5 _ (Tropic.spot_intro qq11 qq19 2 qq5 31 rfl rfl) a _
                                         (@Tropic.spot_intro qq11 qq19 3 a 31 rfl rfl) b _ (@Tropic.spot_intro qq11 qq19 4 b 31 rfl rfl) (@Tropic.Op.subRow qq11 b a)) _ (@Tropic.Lin.radd qq11 qq19 _ _
                                         (@Tropic.spot_intro qq11 qq19 5 _ 31 rfl rfl) b _ (@Tropic.spot_intro qq11 qq19 4 b 31 rfl rfl) a _ (@Tropic.spot_intro qq11 qq19 3 a 31 rfl rfl) (@Tropic.Op.subRow qq11 a b)))
                                       have qq54 := Tropic.spot_intro qq11 qq19 5 (Tropic.Op.sub qq11 a b) 31 rfl rfl
                                       have qq55 := @Iff.mp _ (Tropic.Good qq11 true true (Tropic.Op.sub qq11 a b)) (Tropic.Op.leSub qq11 a b) hab
                                       have qq56 := Tropic.Lin.plus _ _ _ _ _ qq53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq54 qq55)
                                       have qq58 := fun (qq52 : ¬Tropic.Good qq11 true false qq5) => Tropic.Lin.finish qq11 qq19 true qq5 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro qq11 qq19 2 qq5 31 rfl rfl)
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 5)))) qq56 0 (@Tropic.checked qq11 qq19 _ 31 rfl rfl) qq52
                                       have qq60 := fun (qq51 : Tropic.Promo qq11 false qq17 qq5) => Tropic.Step.promo_sign _ _ _ _ qq51 (Classical.byContradiction qq58)
                                       have qq61 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 2 qq5 31 rfl rfl) qq60
                                       have qq62 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 2)) qq61 2
                                       have qq66 := fun (qq44 : ¬Tropic.Promo qq11 true qq17 qq6) => have qq63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 18 qq6 31 rfl rfl) qq44 :);
                                         have qq64 := (Tropic.Lin.plus _ _ _ _ _ qq62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))) qq63 :);
                                         (Tropic.Lin.finish qq11 qq19 true qq17 true (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                            (Tropic.Pack.spot (Nat.pow 31 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 2)
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))))) (Tropic.Lin.plus _ _ _ _ _ qq50 _ qq64) 3 (@Tropic.checked qq11 qq19 _ 31 rfl rfl) (Tropic.Step.pos_one qq11) :)
                                       have qq67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq66)
                                       have qq68 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq11 qq19 18 qq6 31 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 19 qq18 31 rfl rfl) rfl (Tropic.Step.cmp_link _ qq38 _ _ qq67 qq42)
                                       have qq69 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ qq43
                                       have qq70 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ qq68
                                       have qq73 := fun (qq71 : Tropic.Good qq11 false false qq18) => Tropic.Step.cmp_link _ qq38 _ _ qq67 qq42 (@Iff.mp _ _ (@Tropic.Step.inv_good qq11 qq6 qq18 rfl _ _) qq71)
                                       have qq74 := Tropic.Step.prod_nz qq11 qq2 qq18 qq7 (Tropic.Op.divRow qq11 qq2 qq6) qq41 qq73
                                       have qq75 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq11 qq19 8 qq2 31 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 19 qq18 31 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 20 qq7 31 rfl rfl)
                                         (Tropic.Op.divRow qq11 qq2 qq6) qq74
                                       have qq76 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ qq75)
                                       have qq78 := Tropic.Step.inv_good qq11 qq8 qq9 rfl false false
                                       have qq85 := Tropic.Lin.ofZero _ _ true qq6 _ (@Tropic.Lin.rzPlus qq11 qq19 _ (@Tropic.Lin.rzNeg qq11 qq19 _ qq45) _ (@Tropic.Lin.rzPlus qq11 qq19 _ (@Tropic.Lin.rzNeg qq11 qq19 _ qq48) _
                                         (@Tropic.Lin.radd qq11 qq19 _ _ (Tropic.spot_intro qq11 qq19 22 4 31 rfl rfl) _ _ qq46 qq6 _ (Tropic.spot_intro qq11 qq19 18 qq6 31 rfl rfl) rfl)))
                                       have qq89 := fun (qq87 : ¬Tropic.Cmp qq11 (Scale.v g) qq17 qq15) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 qq15) (@Iff.refl _) bad (@Iff.mpr _ _ (@Iff.refl _) qq87)
                                       have qq90 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 10 qq15 31 rfl rfl) (Classical.byContradiction qq89) qq42
                                         (Tropic.Mag.rootMark qq11 (Scale.v g))
                                       have qq112 := fun (qq110 : ¬Tropic.Good qq11 true false qq2) => @Iff.mp (0 < qq2) (¬Tropic.Good qq11 true true qq2) (Tropic.Op.ltNot qq11 qq14 qq2) pos (Tropic.Step.sign_cover _ _ qq110)
                                       have qq115 := fun (qq113 : ¬Tropic.Good qq11 true false qq18) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq66) (@Iff.mp _ _ (@Tropic.Step.inv_good qq11 qq6 qq18 rfl _ _)
                                         (@Tropic.Step.sign_cover qq11 qq18 qq113))
                                       have qq116 := Tropic.Step.prod_sign qq11 qq2 qq18 qq7 (Tropic.Op.divRow qq11 qq2 qq6) false false (Classical.byContradiction qq112) (Classical.byContradiction qq115)
                                       have qq118 := fun (qq109 : Tropic.Good qq11 true true qq7) => Tropic.Step.prod_nz qq11 qq2 qq18 qq7 (Tropic.Op.divRow qq11 qq2 qq6) qq41 qq73 (Tropic.Step.sign_zero _ _ qq116 qq109)
                                       have qq131 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq66)
                                       have qq143 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq89) qq42
                                       have qq152 := fun (qq150 : ¬Tropic.Good qq11 true false ε) => @Iff.mp (0 < ε) (¬Tropic.Good qq11 true true ε) (Tropic.Op.ltNot qq11 qq14 ε) p (Tropic.Step.sign_cover _ _ qq150)
                                       have qq153 := Tropic.Lin.ofGood _ _ _ qq16 _ _ _ (Tropic.spot_intro qq11 qq19 1 ε 31 rfl rfl) (Classical.byContradiction qq152)
                                       have qq154 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) qq153 4
                                       have qq155 := Tropic.spot_intro qq11 qq19 13 (2 * ε * qq5) 31 rfl rfl
                                       have qq158 := Tropic.spot_intro qq11 qq19 15 (Tropic.Op.sub qq11 (4 * ε + 2 * ε * qq5) qq2) 31 rfl rfl
                                       have qq159 := @Iff.mp _ (Tropic.Good qq11 true true (Tropic.Op.sub qq11 (4 * ε + 2 * ε * qq5) qq2)) (@Tropic.Op.leSub qq11 _ qq2) eq
                                       have qq174 := Tropic.checked qq11 qq19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 31 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) 2))) 31 rfl rfl
                                       have qq175 := @Iff.mp (0 < ε) (¬Tropic.Good qq11 true true ε) (Tropic.Op.ltNot qq11 qq14 ε) p
                                       have qq177 := fun (qq1 : ¬Scale.Mod g qq9) => have qq80 := (fun (qq77 : Tropic.Good qq11 false false qq8) => Tropic.Step.cmp_z qq11 (Scale.v g) qq9 qq17 qq1 (Iff.mpr qq78 qq77) :);
                                         have qq81 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq11 qq19 21 qq8 31 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 17 qq9 31 rfl rfl) rfl qq80 :); have qq82 := (Tropic.Mag.ofUnit _ _
                                         (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ qq81) :); have qq83 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq69 _ qq70) _ (Tropic.Mag.plus _ _ _ _ qq76 _ qq82) :); have qq97 := (fun
                                         (qq94 : Tropic.Promo qq11 true qq17 qq8) => have qq95 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq69 2) _ (@Tropic.Mag.plus qq11 qq19 _ _ qq82 _ (@Tropic.Mag.weak qq11 qq19 _ qq38 qq17 _
                                         (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl) qq8 _ (Tropic.spot_intro qq11 qq19 21 qq8 31 rfl rfl) (@Tropic.Step.promo_cmp qq11 qq17 qq8 _ qq94) qq42 (@Tropic.Mag.twoMark qq11 _))) :);
                                         have qq96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 17 qq9 31 rfl rfl) qq1 qq42 _ qq95
                                         (@Tropic.checked qq11 qq19 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq96 :) :); have qq98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 21 qq8 31 rfl rfl) qq97 :);
                                         have qq103 := (fun (qq93 : ¬Tropic.Cmp qq11 qq38 qq17 (Tropic.Op.sub qq11 qq17 qq8)) => have qq99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro qq11 qq19 25 _ 31 rfl rfl) qq93 :);
                                         have qq100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) qq98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))) qq99 :);
                                         have qq101 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq19 _ qq17 _ (@Tropic.Lin.radd qq11 qq19 _ _ (@Tropic.spot_intro qq11 qq19 25 _ 31 rfl rfl) qq8 _
                                         (Tropic.spot_intro qq11 qq19 21 qq8 31 rfl rfl) qq17 _ (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl) (@Tropic.Op.subRow qq11 qq17 qq8))) _ qq100 :); (Tropic.Lin.finish qq11 qq19 true qq17 true
                                         (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.spot
                                         (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 25))))) qq101 0 (@Tropic.checked qq11 qq19 _ 31 rfl rfl) (Tropic.Step.pos_one qq11) :) :); have qq104 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq103) qq42 :);
                                         have qq105 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq11 qq7 qq8) true (Tropic.Op.minComp _ _ _ qq104) :); have qq106 := (Tropic.Lin.ofGood _ _ _ qq7 _ _ _
                                         (@Tropic.spot_intro qq11 qq19 24 _ 31 rfl rfl) qq105 :); have qq120 := (fun (qq91 : ¬Tropic.Promo qq11 true qq7 qq8) => have qq92 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                         (Tropic.spot_intro qq11 qq19 21 qq8 31 rfl rfl) qq91 :); have qq107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) qq92 (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 24))) qq106 :); have qq108 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq19 _ qq7 _ (@Tropic.Lin.radd qq11 qq19 _ _ (@Tropic.spot_intro qq11 qq19 24 _ 31 rfl rfl) qq8 _
                                         (Tropic.spot_intro qq11 qq19 21 qq8 31 rfl rfl) qq7 _ (Tropic.spot_intro qq11 qq19 20 qq7 31 rfl rfl) (@Tropic.Op.subRow qq11 qq7 qq8))) _ qq107 :); (Tropic.Lin.finish qq11 qq19 true qq7 true
                                         (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.spot_intro qq11 qq19 20 qq7 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.Pack.spot
                                         (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 24))))) qq108 0 (@Tropic.checked qq11 qq19 _ 31 rfl rfl) qq118 :) :); have qq121 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq120) :);
                                         have qq122 := (Tropic.Mag.weak _ _ _ qq38 _ _ (Tropic.spot_intro qq11 qq19 20 qq7 31 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 21 qq8 31 rfl rfl) qq121 qq74 (Tropic.Mag.twoMark qq11 (Scale.v g)) :);
                                         have qq139 := (fun (qq37 : Tropic.Cmp qq11 qq38 qq15 qq2) => have qq125 := (fun (qq86 : Tropic.Cmp qq11 qq38 qq6 qq17) => have qq123 := (Tropic.Mag.plus _ _ _ _
                                         (Tropic.Mag.plus _ _ _ _ qq90 _ qq122) _ (@Tropic.Mag.plus qq11 qq19 _ _ (@Tropic.Mag.weak qq11 qq19 _ qq38 qq6 _ (Tropic.spot_intro qq11 qq19 18 qq6 31 rfl rfl) qq17 _
                                         (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl) qq86 (Tropic.Step.cmp_link _ qq38 _ _ qq67 qq42) (Tropic.Mag.twoMark qq11 (Scale.v g))) _ (@Tropic.Mag.weak qq11 qq19 _ qq38 qq15 _
                                         (Tropic.spot_intro qq11 qq19 10 qq15 31 rfl rfl) qq2 _ (Tropic.spot_intro qq11 qq19 8 qq2 31 rfl rfl) qq37 (@Tropic.Step.cmp_link qq11 _ qq17 qq15 (Classical.byContradiction qq89) qq42)
                                         (Tropic.Mag.twoMark qq11 (Scale.v g)))) :); have qq124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl) _ _
                                         (Tropic.spot_intro qq11 qq19 17 qq9 31 rfl rfl) qq1 qq42 _ (Tropic.Mag.plus _ _ _ _ qq83 _ qq123) (@Tropic.checked qq11 qq19 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq124 :) :);
                                         have qq126 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl) qq125 :); have qq127 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 16))) qq126 4 :); have qq133 := (fun (qq84 : ¬Tropic.Cmp qq11 qq38 qq6 qq5) => have qq128 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                         (Tropic.spot_intro qq11 qq19 2 qq5 31 rfl rfl) qq84 :); have qq129 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) qq128 2 :);
                                         have qq130 := (Tropic.Lin.plus _ _ _ _ _ qq85 _ (Tropic.Lin.plus _ _ _ _ _ qq127 _ qq129) :); (Tropic.Lin.finish qq11 qq19 true qq6 true (Tropic.Pack.spot (Nat.pow 31 18))
                                         (Tropic.spot_intro qq11 qq19 18 qq6 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 22)) 1) (Tropic.Pack.swap
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 23)) 1) (Tropic.Pack.swap
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 31 18)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 2))) 2))) qq130 0 (@Tropic.checked qq11 qq19 _ 31 rfl rfl) qq131 :) :); have qq134 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq133)
                                         (Tropic.Step.cmp_link _ qq38 _ _ qq67 qq42) :); have qq135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 2 qq5 31 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl) hb qq134
                                         (Tropic.Mag.rootMark qq11 (Scale.v g)) :); have qq136 := (Tropic.Mag.plus _ _ _ _ qq122 _ (@Tropic.Mag.plus qq11 qq19 _ _ (@Tropic.Mag.weak qq11 qq19 _ qq38 qq6 _
                                         (Tropic.spot_intro qq11 qq19 18 qq6 31 rfl rfl) qq5 _ (Tropic.spot_intro qq11 qq19 2 qq5 31 rfl rfl) (Classical.byContradiction qq133) (Tropic.Step.cmp_link _ qq38 _ _ qq67 qq42)
                                         (Tropic.Mag.twoMark qq11 (Scale.v g))) _ (@Tropic.Mag.weak qq11 qq19 _ qq38 qq15 _ (Tropic.spot_intro qq11 qq19 10 qq15 31 rfl rfl) qq2 _ (Tropic.spot_intro qq11 qq19 8 qq2 31 rfl rfl) qq37
                                         (@Tropic.Step.cmp_link qq11 _ qq17 qq15 (Classical.byContradiction qq89) qq42) (Tropic.Mag.twoMark qq11 (Scale.v g)))) :); have qq137 := (Tropic.Mag.plus _ _ _ _
                                         (Tropic.Mag.plus _ _ _ _ qq135 _ qq90) _ qq136 :); have qq138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 16 qq17 31 rfl rfl) _ _
                                         (Tropic.spot_intro qq11 qq19 17 qq9 31 rfl rfl) qq1 qq42 _ (Tropic.Mag.plus _ _ _ _ qq83 _ qq137) (@Tropic.checked qq11 qq19 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq138 :) :);
                                         have qq140 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq11 qq19 8 qq2 31 rfl rfl) qq139 :); have qq145 := (fun (qq33 : Tropic.Good qq11 false false qq16) =>
                                         have qq141 := (Tropic.Lin.ofGood _ _ _ qq15 _ _ _ (Tropic.spot_intro qq11 qq19 9 qq16 31 rfl rfl) qq33 :); have qq142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8)) qq140
                                         (Tropic.Pack.spot (Nat.pow 31 9)) qq141 :); (Tropic.Lin.finish qq11 qq19 false qq15 false (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro qq11 qq19 10 qq15 31 rfl rfl) (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq142) 0
                                         (@Tropic.checked qq11 qq19 _ 31 rfl rfl) qq143 :) :); have qq146 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq11 qq15 qq14) true (Tropic.Op.maxComp qq11 qq13 qq14 qq145) :);
                                         have qq147 := (Tropic.Lin.ofGood _ _ _ qq16 _ _ _ (@Tropic.spot_intro qq11 qq19 11 _ 31 rfl rfl) qq146 :); have qq148 := (Tropic.Lin.plus _ _ _ _ _ qq32 (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 11))) qq147 :); have qq149 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq16 _ qq29) _ qq148 :); have qq167 := (fun (qq162 : Tropic.Good qq11 true true qq16) =>
                                         have qq163 := (Tropic.Step.sign_zero _ qq16 (Tropic.Op.maxX qq11 qq13 qq14) qq162 :); have qq164 := (Tropic.Lin.ofGood _ _ false qq15 false _ _
                                         (Tropic.spot_intro qq11 qq19 9 qq16 31 rfl rfl) qq163 :); have qq165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8)) qq140 (Tropic.Pack.spot (Nat.pow 31 9)) qq164 :);
                                         (Tropic.Lin.finish qq11 qq19 false qq15 false (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro qq11 qq19 10 qq15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq165) 0 (@Tropic.checked qq11 qq19 _ 31 rfl rfl) qq143 :) :);
                                         have qq169 := (fun (qq22 : Tropic.Good qq11 true false (2 * ε)) => have qq156 := (Tropic.Step.prod_sign qq11 (2 * ε) qq5 (2 * ε * qq5) rfl false false qq22 (Classical.byContradiction qq58) :);
                                         have qq157 := (Tropic.Lin.ofGood _ _ _ qq16 false _ _ qq155 qq156 :); have qq160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 13)) qq157 (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 15))) (Tropic.Lin.ofGood _ _ _ qq16 _ _ _ qq158 qq159) :); have qq161 := (Tropic.Lin.plus _ _ _ _ _ qq149 _ (Tropic.Lin.plus _ _ _ _ _ qq154 _ qq160) :);
                                         (Tropic.Lin.finish qq11 qq19 true qq16 true (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.spot_intro qq11 qq19 9 qq16 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                         (Nat.pow 31 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot
                                         (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) 2) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 31 15)))))) qq161 0 (@Tropic.checked qq11 qq19 _ 31 rfl rfl) qq167 :) :); have qq171 := (fun (qq21 : Tropic.Promo qq11 true ε (2 * ε)) =>
                                         Tropic.Step.promo_sign _ _ _ _ qq21 (Tropic.Step.sign_cover _ _ qq169) :); have qq172 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 0 (2 * ε) 31 rfl rfl) qq171 :);
                                         have qq173 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ qq20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) qq172 :);
                                         (Tropic.Lin.finish qq11 qq19 true ε true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro qq11 qq19 1 ε 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                            (Nat.pow 31 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) qq173 1 qq174 qq175 :)
                                       exact Classical.byContradiction qq177)
  obtain ⟨δ,d0,d1,dm,hsmall⟩ := small ε p q em

  obtain ⟨n,t,bounds,endpt,step,lim⟩ : ∃ n : ℕˢ, ∃ t : HFin n ⟶ᵢ fixed ℝ,
      (∀ i, a ≤ t i ∧ t i ≤ b) ∧ (∃ i, t i = b) ∧
      (∀ i, ¬ t i - a ≤ δ → ∃ j, t j = t i - δ) ∧
      (n:ℝˢ) ≤ (b-a)/δ + 1 := by
    (suffices qqq0 : ∀ {a b : ℝ}, a ≤ b → ∀ (δ : ℝ), OfNat.ofNat (nat_lit 0) < δ → ∃ (n : ℕ)
       (t : Fin n → ℝ), (∀ (i : Fin n), a ≤ t i ∧ t i ≤ b) ∧ (∃ (i : Fin n), t i = b) ∧ (∀ (i : Fin n), ¬t i - a ≤ δ → ∃ (j : Fin n), t j = t i - δ) ∧ Nat.cast n ≤ (b - a) / δ + OfNat.ofNat (nat_lit 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq4 := fixed ℝ
        let qq25 := GermKit.U.standard Type
        have qq106 := @instAddHy._proof_1 ℝ Real.instAdd ((b - a) / δ) 1
        have qq107 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (b - a) δ
        have qq131 := fun (qq1 : ShelfModel.Stage) => have qq129 := (fun (qq2 : ShelfModel.Sample → ℝ) (qq3 : Rep qq1 a qq2) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ a _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
          have qq127 := (fun (qq5 : ShelfModel.Sample → ℝ) (qq6 : Rep qq1 b qq5) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ b _ qq5 qq7 qq6 :); have qq9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq8 :);
          have qq126 := (fun (qq10 : Reidx qq1) (qq11 : ∀ (i : ShelfModel.Sample), qq2 (qq10.run i) ≤ qq5 (qq10.run i)) => have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ 0 _ (fun i => 0)
          (@Transfer.Prog.models_empty qq10.stage) (@Transfer.tr_std qq10.stage ℝ 0) :); have qq124 := (fun (qq12 : ShelfModel.Sample → ℝ) (qq13 : Rep qq10.stage δ qq12) => have qq15 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) qq4 _ δ _ qq12 qq14 qq13 :); have qq16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq15 :); have qq123 := (fun (qq17 : Reidx qq10.stage) (qq18 : ∀ (i : ShelfModel.Sample), 0 < qq12 (qq17.run i)) =>
          have qq118 : (∀ (qq19 : Obj.El (fixed ℕ)) (qq20 : Reidx qq17.stage) (qq21 : ShelfModel.Sample → ℕ), Rep qq20.stage (α := fun (i : ShelfModel.Sample) => ℕ) qq19 qq21 → Transfer.Tr qq20.stage (∃ (x : Obj.El (Arr
            (HFin qq19) qq4)), (∀ (i : Obj.El (HFin qq19)), a ≤ ieval x i ∧ ieval x i ≤ b) ∧ (∃ (i : Obj.El (HFin qq19)), ieval x i = b) ∧ (∀ (i : Obj.El (HFin qq19)), ¬ieval x i - a ≤ δ → ∃ (j : Obj.El
            (HFin qq19)), ieval x j = ieval x i - δ) ∧ hnatCast qq19 ≤ (b - a) / δ + OfNat.ofNat (nat_lit 1)) fun (i : ShelfModel.Sample) => ∃ (y : Sigma.snd (β := fun (ρ : Unit) => Type) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type) =>
            Type) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Fin (qq21 i))) ℝ)) → Sigma.snd (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) =>
            Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Fin (qq21 i))) ℝ)), (∀ (i_1 : Fin (qq21 i)), qq2 (qq10.run (qq17.run (qq20.run i))) ≤ y i_1 ∧ y i_1 ≤ qq5 (qq10.run (qq17.run (qq20.run i)))) ∧ (∃ (i_1 : Sigma.snd (β := fun
            (ρ : Unit) => Type) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Fin (qq21 i))) ℝ))), y i_1 = qq5 (qq10.run (qq17.run
            (qq20.run i)))) ∧ (∀ (i_1 : Fin (qq21 i)), ¬y i_1 - qq2 (qq10.run (qq17.run (qq20.run i))) ≤ qq12 (qq17.run (qq20.run i)) → ∃ (j : Sigma.snd (β := fun (ρ : Unit) => Type) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type) => Type)
            (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Fin (qq21 i))) ℝ))), y j = y i_1 - qq12 (qq17.run (qq20.run i))) ∧ Nat.cast (qq21 i) ≤ (qq5 (qq10.run (qq17.run
            (qq20.run i))) - qq2 (qq10.run (qq17.run (qq20.run i)))) / qq12 (qq17.run (qq20.run i)) + OfNat.ofNat (nat_lit 1)) := (fun (qq19 : Obj.El (fixed ℕ)) (qq20 : Reidx qq17.stage) (qq21 : ShelfModel.Sample → ℕ)
          (qq22 : Rep qq20.stage qq19 qq21) => have qq23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq19 _ qq21 (@Transfer.Prog.models_empty qq20.stage) qq22 :); have qq24 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ qq23 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq25 _ (HFin qq19) _ (fun i => Fin (qq21 i)) (@Transfer.Prog.models_empty qq20.stage) qq24 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq25 _ qq4 _ (fun i => ℝ) qq26 (@Transfer.tr_std qq20.stage Type ℝ) :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq27 :); let qq30 := (Arr (HFin qq19) qq4 :); have qq40 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq3 qq10) qq17) qq20 :); have qq50 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq10) qq17) qq20 :); have qq116 := (fun (qq29 : Obj.El qq30) (qq31 : Reidx qq20.stage) (qq32 : (i : ShelfModel.Sample) → Fin (qq21
          (qq31.run i)) → ℝ) (qq33 : Rep qq31.stage qq29 qq32) => have qq34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq19 _ (fun i => qq21 (qq31.run i)) (@Transfer.Prog.models_empty qq31.stage) (Rep.reidx qq22 qq31) :);
          have qq35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq34 :); have qq53 := (fun (qq36 : Obj.El (HFin qq19)) (qq37 : Reidx qq31.stage) (qq38 : (i : ShelfModel.Sample) → Fin (qq21 (qq31.run (qq37.run i))))
          (qq39 : Rep qq37.stage qq36 qq38) => have qq41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ a _ (fun i => qq2 (qq10.run (qq17.run (qq20.run (qq31.run (qq37.run i)))))) (@Transfer.Prog.models_empty qq37.stage) (Rep.reidx
          (Rep.reidx qq40 qq31) qq37) :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) qq25 _ (HFin qq19) _ (fun i => Fin (qq21 (qq31.run (qq37.run i)))) (@Transfer.Prog.models_empty qq37.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq19 _ _ (@Transfer.Prog.models_empty qq37.stage) (@Rep.reidx _ _ _ qq19 _ (Rep.reidx qq22 qq31) qq37))) :);
          have qq43 := (Transfer.Prog.models_push _ (fun ρ => Type) qq25 _ qq4 _ (fun i => ℝ) qq42 (@Transfer.tr_std qq37.stage Type ℝ) :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq30 _ qq29 _ (fun i => qq32
          (qq37.run i)) qq43 (Rep.reidx qq33 qq37) :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin qq19) _ qq36 _ qq38 qq44 qq39 :); have qq46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
          (HFin qq19) qq4 qq29 qq36) _ qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (ieval qq29 qq36) _ (fun i => qq32 (qq37.run i) (qq38 i)) qq41 qq46 :); have qq48 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ qq47 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (ieval qq29 qq36) _ (fun i => qq32 (qq37.run i) (qq38 i)) (@Transfer.Prog.models_empty qq37.stage) qq46 :);
          have qq51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ b _ (fun i => qq5 (qq10.run (qq17.run (qq20.run (qq31.run (qq37.run i)))))) qq49 (Rep.reidx (Rep.reidx qq50 qq31) qq37) :); have qq52 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq51 :); (Transfer.tr_and _ _ _ _ qq48 qq52 :) :); have qq54 := (@Transfer.tr_all qq31.stage (HFin qq19) (fun i => Fin (qq21 (qq31.run i))) (fun i => a ≤ ieval qq29 i ∧ ieval qq29 i ≤ b) (fun i i_1 =>
          qq2 (qq10.run (qq17.run (qq20.run (qq31.run i)))) ≤ qq32 i i_1 ∧ qq32 i i_1 ≤ qq5 (qq10.run (qq17.run (qq20.run (qq31.run i))))) qq35 qq53 :); have qq65 := (fun (qq55 : Obj.El (HFin qq19)) (qq56 : Reidx qq31.stage)
          (qq57 : (i : ShelfModel.Sample) → Fin (qq21 (qq31.run (qq56.run i)))) (qq58 : Rep qq56.stage qq55 qq57) => have qq59 := (Transfer.Prog.models_push _ (fun ρ => Type) qq25 _ (HFin qq19) _ (fun i => Fin (qq21 (qq31.run
          (qq56.run i)))) (@Transfer.Prog.models_empty qq56.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq19 _ _ (@Transfer.Prog.models_empty qq56.stage) (@Rep.reidx _ _ _ qq19 _
          (Rep.reidx qq22 qq31) qq56))) :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => Type) qq25 _ qq4 _ (fun i => ℝ) qq59 (@Transfer.tr_std qq56.stage Type ℝ) :); have qq61 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) qq30 _ qq29 _ (fun i => qq32 (qq56.run i)) qq60 (Rep.reidx qq33 qq56) :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin qq19) _ qq55 _ qq57 qq61 qq58 :);
          have qq63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin qq19) qq4 qq29 qq55) _ qq62 :); (Transfer.tr_eq _ _ (ieval qq29 qq55) _ _ _ qq63 (@Rep.reidx _ qq4 _ b _ (Rep.reidx qq50 qq31) qq56) :) :);
          have qq66 := (Transfer.tr_ex (HFin qq19) _ (fun i => ieval qq29 i = b) (fun i i_1 => qq32 i i_1 = qq5 (qq10.run (qq17.run (qq20.run (qq31.run i))))) qq35 qq65 :); have qq80 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq13 qq17) qq20) qq31 :); have qq102 := (fun (qq67 : Obj.El (HFin qq19)) (qq68 : Reidx qq31.stage) (qq69 : (i : ShelfModel.Sample) → Fin (qq21 (qq31.run (qq68.run i)))) (qq70 : Rep qq68.stage qq67 qq69) =>
          have qq71 := (@instSubHy._proof_1 ℝ Real.instSub (ieval qq29 qq67) a :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type) qq25 _ (HFin qq19) _ (fun i => Fin (qq21 (qq31.run (qq68.run i))))
          (@Transfer.Prog.models_empty qq68.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq19 _ _ (@Transfer.Prog.models_empty qq68.stage) (@Rep.reidx _ _ _ qq19 _
          (Rep.reidx qq22 qq31) qq68))) :); have qq73 := (Transfer.Prog.models_push _ (fun ρ => Type) qq25 _ qq4 _ (fun i => ℝ) qq72 (@Transfer.tr_std qq68.stage Type ℝ) :); have qq74 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) qq30 _ qq29 _ (fun i => qq32 (qq68.run i)) qq73 (Rep.reidx qq33 qq68) :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin qq19) _ qq67 _ qq69 qq74 qq70 :);
          have qq76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin qq19) qq4 qq29 qq67) _ qq75 :); have qq77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (ieval qq29 qq67) _ (fun i => qq32 (qq68.run i) (qq69 i))
          (@Transfer.Prog.models_empty qq68.stage) qq76 :); have qq78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ a _ (fun i => qq2 (qq10.run (qq17.run (qq20.run (qq31.run (qq68.run i)))))) qq77 (@Rep.reidx _ qq4 _ a _
          (Rep.reidx qq40 qq31) qq68) :); have qq79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (ieval qq29 qq67 - a) _ (fun i => qq32 (qq68.run i) (qq69 i) - qq2 (qq10.run (qq17.run (qq20.run (qq31.run (qq68.run i))))))
          (@Transfer.Prog.models_empty qq68.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq71 _ qq78) :); have qq81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ δ _ (fun i => qq12 (qq17.run (qq20.run (qq31.run (qq68.run i))))) qq79
          (Rep.reidx qq80 qq68) :); have qq82 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq81 :); have qq95 := (@instSubHy._proof_1 ℝ Real.instSub (ieval qq29 qq67) δ :); have qq99 := (fun (qq83 : Obj.El (HFin qq19))
          (qq84 : Reidx qq68.stage) (qq85 : (i : ShelfModel.Sample) → Fin (qq21 (qq31.run (qq68.run (qq84.run i))))) (qq86 : Rep qq84.stage qq83 qq85) => have qq87 := (Rep.reidx (Rep.reidx (Rep.reidx qq22 qq31) qq68) qq84 :);
          have qq88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq19 _ (fun i => qq21 (qq31.run (qq68.run (qq84.run i)))) (@Transfer.Prog.models_empty qq84.stage) qq87 :); have qq89 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ qq88 :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => Type) qq25 _ (HFin qq19) _ (fun i => Fin (qq21 (qq31.run (qq68.run (qq84.run i))))) (@Transfer.Prog.models_empty qq84.stage) qq89 :);
          have qq91 := (Transfer.Prog.models_push _ (fun ρ => Type) qq25 _ qq4 _ (fun i => ℝ) qq90 (@Transfer.tr_std qq84.stage Type ℝ) :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq30 _ qq29 _ (fun i => qq32
          (qq68.run (qq84.run i))) qq91 (Rep.reidx (Rep.reidx qq33 qq68) qq84) :); have qq93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin qq19) _ qq83 _ qq85 qq92 qq86 :); have qq94 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 (HFin qq19) qq4 qq29 qq83) _ qq93 :); have qq96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (ieval qq29 qq67) _ (fun i => qq32 (qq68.run (qq84.run i)) (qq69 (qq84.run i)))
          (@Transfer.Prog.models_empty qq84.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq4 (@ieval._proof_1 (HFin qq19) qq4 qq29 qq67) _ (@Transfer.Prog.models_push _ _ _ _ _ qq67 _ _ qq92 (@Rep.reidx _ _ _ qq67 qq69 qq70 qq84))) :);
          have qq97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ δ _ (fun i => qq12 (qq17.run (qq20.run (qq31.run (qq68.run (qq84.run i)))))) qq96 (@Rep.reidx _ qq4 _ δ _ (Rep.reidx qq80 qq68) qq84) :); (Transfer.tr_eq _ _
          (ieval qq29 qq83) _ _ _ qq94 (Transfer.Prog.rep_read _ _ _ _ _ qq95 _ qq97) :) :); have qq100 := (@Transfer.tr_ex qq68.stage (HFin qq19) (fun i => Fin (qq21 (qq31.run (qq68.run i)))) (fun j => ieval qq29 j = ieval qq29 qq67 - δ)
          (fun i j => qq32 (qq68.run i) j = qq32 (qq68.run i) (qq69 i) - qq12 (qq17.run (qq20.run (qq31.run (qq68.run i))))) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq19 _ _
          (@Transfer.Prog.models_empty qq68.stage) (@Rep.reidx _ _ _ qq19 _ (Rep.reidx qq22 qq31) qq68))) qq99 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ qq82) qq100 :) :); have qq103 := (Transfer.tr_all (HFin qq19) _ (fun i =>
          ¬ieval qq29 i - a ≤ δ → ∃ j, ieval qq29 j = ieval qq29 i - δ) (fun i i_1 => ¬qq32 i i_1 - qq2 (qq10.run (qq17.run (qq20.run (qq31.run i)))) ≤ qq12 (qq17.run (qq20.run (qq31.run i))) → ∃ j, qq32 i j = qq32 i i_1 - qq12 (qq17.run
          (qq20.run (qq31.run i)))) qq35 qq102 :); have qq104 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast qq19) _ qq34 :); have qq105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (hnatCast qq19) _
          (fun i => Nat.cast (qq21 (qq31.run i))) (@Transfer.Prog.models_empty qq31.stage) qq104 :); have qq108 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub b a) _ (@Transfer.Prog.models_push _ _ _ qq4 _ a _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ b _ _ (@Transfer.Prog.models_empty qq31.stage) (Rep.reidx qq50 qq31)) (Rep.reidx qq40 qq31)) :); have qq109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (b - a) _ (fun i =>
          qq5 (qq10.run (qq17.run (qq20.run (qq31.run i)))) - qq2 (qq10.run (qq17.run (qq20.run (qq31.run i))))) (@Transfer.Prog.models_empty qq31.stage) qq108 :); have qq110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ δ _ (fun i =>
          qq12 (qq17.run (qq20.run (qq31.run i)))) qq109 qq80 :); have qq111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ ((b - a) / δ) _ (fun i => (qq5 (qq10.run (qq17.run (qq20.run (qq31.run i)))) - qq2 (qq10.run (qq17.run (qq20.run
          (qq31.run i))))) / qq12 (qq17.run (qq20.run (qq31.run i)))) (@Transfer.Prog.models_empty qq31.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq107 _ qq110) :); have qq112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ 1 _ (fun i =>
          1) qq111 (@Transfer.tr_std qq31.stage ℝ 1) :); have qq113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ ((b - a) / δ + 1) _ (fun i => (qq5 (qq10.run (qq17.run (qq20.run (qq31.run i)))) - qq2 (qq10.run (qq17.run (qq20.run
          (qq31.run i))))) / qq12 (qq17.run (qq20.run (qq31.run i))) + 1) qq105 (Transfer.Prog.rep_read _ _ _ _ _ qq106 _ qq112) :); have qq114 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq113 :);
          have qq115 := (Transfer.tr_and _ _ _ _ qq66 (Transfer.tr_and _ _ _ _ qq103 qq114) :); (Transfer.tr_and _ _ _ _ qq54 qq115 :) :); (Transfer.tr_ex qq30 _ (fun t => (∀ (i : Obj.El
          (HFin qq19)), a ≤ ieval t i ∧ ieval t i ≤ b) ∧ (∃ i, ieval t i = b) ∧ (∀ (i : Obj.El (HFin qq19)), ¬ieval t i - a ≤ δ → ∃ j, ieval t j = ieval t i - δ) ∧ hnatCast qq19 ≤ (b - a) / δ + 1) (fun i t => (∀ (i_1 : Fin (qq21 i)), qq2
          (qq10.run (qq17.run (qq20.run i))) ≤ t i_1 ∧ t i_1 ≤ qq5 (qq10.run (qq17.run (qq20.run i)))) ∧ (∃ i_1, t i_1 = qq5 (qq10.run (qq17.run (qq20.run i)))) ∧ (∀ (i_1 : Fin (qq21 i)), ¬t i_1 - qq2 (qq10.run (qq17.run
          (qq20.run i))) ≤ qq12 (qq17.run (qq20.run i)) → ∃ j, t j = t i_1 - qq12 (qq17.run (qq20.run i))) ∧ Nat.cast (qq21 i) ≤ (qq5 (qq10.run (qq17.run (qq20.run i))) - qq2 (qq10.run (qq17.run (qq20.run i)))) / qq12 (qq17.run
          (qq20.run i)) + 1) qq28 qq116 :) :); have qq119 := (Transfer.tr_ex _ _ (fun n => ∃ t, (∀ (i : Obj.El (HFin n)), a ≤ ieval t i ∧ ieval t i ≤ b) ∧ (∃ i, ieval t i = b) ∧ (∀ (i : Obj.El
          (HFin n)), ¬ieval t i - a ≤ δ → ∃ j, ieval t j = ieval t i - δ) ∧ hnatCast n ≤ (b - a) / δ + 1) (fun (i : ShelfModel.Sample) (n : ℕ) => ∃ (t : Fin n → ℝ), (∀ (i_1 : Fin n), qq2 (qq10.run (qq17.run i)) ≤ t i_1 ∧ t i_1 ≤ qq5
          (qq10.run (qq17.run i))) ∧ (∃ (i_1 : Fin n), t i_1 = qq5 (qq10.run (qq17.run i))) ∧ (∀ (i_1 : Fin n), ¬t i_1 - qq2 (qq10.run (qq17.run i)) ≤ qq12 (qq17.run i) → ∃ (j : Fin n), t j = t i_1 - qq12 (qq17.run i)) ∧ Nat.cast n ≤ (qq5
          (qq10.run (qq17.run i)) - qq2 (qq10.run (qq17.run i))) / qq12 (qq17.run i) + OfNat.ofNat (nat_lit 1)) (@Transfer.tr_std qq17.stage Type ℕ) qq118 :); have qq121 := (fun (qq120 : ShelfModel.Sample) => qqq0 (qq11 (qq17.run qq120)) _
          (qq18 qq120) :); (Transfer.doneBase qq17.stage _ (Transfer.finish _ _ qq119 qq121) :) :); (Transfer.dischargeProof _ _ _ d0 _ qq16 qq123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq10.stage Type ℝ) qq124 :) :);
          (Transfer.dischargeProof _ _ _ hab _ qq9 qq126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℝ) qq127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℝ) qq129 :)
        exact Transfer.doneClose _ _ qq131); clear a b telescope_interval hab hb add small lf bad pos ε p q eq em δ d0 d1 dm hsmall; intro a b hab δ d0)
    have p : 0 ≤ (b-a)/δ := div_nonneg (sub_nonneg.mpr hab) d0.le
    refine ⟨⌊(b-a)/δ⌋₊+1, fun i => b - i.val * δ, ?_, ⟨0,by simp⟩, ?_, ?_⟩
    · intro i
      have := (Nat.le_floor_iff p).mp (Nat.lt_succ_iff.mp i.isLt)
      rw [le_div_iff₀ d0] at this
      exact ⟨by linarith, sub_le_self _ (by positivity)⟩
    · intro i h
      have s : i.val + 1 ≤ ⌊(b-a)/δ⌋₊ := by
        rw [Nat.le_floor_iff p, le_div_iff₀ d0]
        push_cast; linarith
      refine ⟨⟨i.val+1, Nat.lt_succ_of_le s⟩, ?_⟩
      dsimp; push_cast; ring
    · push_cast; linarith [Nat.floor_le p]
  have np : 0 ≤ (n:ℝˢ) := by (suffices qqq0 : ∀ (x30 : ℕ), @LE.le ℝ _ 0 (Nat.cast x30) from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have qq13 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℝ 0) :);
                                   have qq11 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 n qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
                                   have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ qq5 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast
                                   (qq2 i)) qq4 qq6 :); have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq7 :); have qq10 := (Transfer.finish _ _ qq8 (fun (qq9 : ShelfModel.Sample) => qqq0 (qq2 qq9)) :);
                                   (Transfer.doneBase qq1 _ qq10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq11 :)
                                 exact Transfer.doneClose _ _ qq13); clear n t bounds endpt step lim; intro n); positivity
  have : Nonempty (HFin n) := ⟨endpt.choose⟩
  have : G.Small (HFin n) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                   let qq2 : (Hy ℝ) := hnatCast n
                                                   have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let qq5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                   have qq7 := fun (qq3 : Tropic.Good qq5 false false δ⁻¹) => @Iff.mp (0 < δ) (¬Tropic.Good qq5 true true δ) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) δ) d0 (@Iff.mp _ _
                                                     (@Tropic.Step.inv_good qq5 δ _ rfl _ _) (@Tropic.Step.of_zero qq5 _ _ qq3))
                                                   let qq8 := Tropic.Step.one qq5
                                                   have qq9 := Tropic.Step.cmp_link qq5 (Scale.v g) (δ⁻¹) qq8 dm qq7
                                                   let qq10 := Tropic.Step.cost qq5 (Scale.v g)
                                                   have qq11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let qq12 := Tropic.Op.sub qq5 δ qq8
                                                   let qq13 : (Tropic.Basis qq5) := { base := 19, env := Tropic.fork qq5 5 (Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq10) (Tropic.fork qq5 1 (fun h => qq8) fun h => Scale.v g))
                                                                                        (Tropic.fork qq5 3 (fun h => qq2) (Tropic.fork qq5 4 (fun h => b - a) fun h => δ⁻¹))) (Tropic.fork qq5 8 (Tropic.fork qq5 6 (fun h => (b - a) / δ)
                                                     (Tropic.fork qq5 7 (fun h => 2) fun h => qq12)) (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => δ) fun h => Tropic.Op.sub qq5 2 (Scale.v g)) (Tropic.fork qq5 11 (fun h =>
                                                     (b - a) / δ + 1) fun h => Tropic.Op.sub qq5 qq2 ((b - a) / δ + 1)))) }
                                                   have qq14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl)
                                                   have qq15 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq14)
                                                   have qq18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq13 _ (@Tropic.Lin.radd qq5 qq13 qq12 _ (@Tropic.spot_intro qq5 qq13 8 qq12 19 rfl rfl) qq8 _
                                                     (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) δ _ (@Tropic.spot_intro qq5 qq13 9 δ 19 rfl rfl) (@Tropic.Op.subRow qq5 δ qq8))) _ (@Tropic.Lin.rzPlus qq5 qq13 _
                                                     (@Tropic.Lin.radd qq5 qq13 _ _ (@Tropic.spot_intro qq5 qq13 6 _ 19 rfl rfl) qq8 _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq13 11 _ 19 rfl rfl) rfl) _
                                                     (@Tropic.Lin.radd qq5 qq13 _ _ (@Tropic.spot_intro qq5 qq13 12 _ 19 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq13 11 _ 19 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq13 3 qq2 19 rfl rfl)
                                                     (@Tropic.Op.subRow qq5 qq2 _)))
                                                   let qq20 := Tropic.Step.two qq5
                                                   have qq21 := Tropic.spot_intro qq5 qq13 2 (Scale.v g) 19 rfl rfl
                                                   have qq23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq5 qq13 7 2 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) _ _ (Tropic.Op.castRow qq5 2)
                                                   have qq24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq5 qq13 _ (@Tropic.Lin.radd qq5 qq13 qq12 _ (@Tropic.spot_intro qq5 qq13 8 qq12 19 rfl rfl) qq8 _
                                                     (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) δ _ (Tropic.spot_intro qq5 qq13 9 δ 19 rfl rfl) (@Tropic.Op.subRow qq5 δ qq8)) 2) _ (@Tropic.Lin.radd qq5 qq13 _ _
                                                     (@Tropic.spot_intro qq5 qq13 10 _ 19 rfl rfl) _ _ qq21 _ _ (Tropic.spot_intro qq5 qq13 7 2 19 rfl rfl) (@Tropic.Op.subRow qq5 _ _))
                                                   have qq25 := Tropic.Lin.ofZero _ _ true δ _ (Tropic.Lin.rzPlus _ _ _ qq23 _ qq24)
                                                   have qq27 := @Iff.mp (δ ≤ 1) (Tropic.Good qq5 true true qq12) (Tropic.Op.leSub qq5 δ qq8) d1
                                                   have qq28 := Tropic.Lin.ofGood _ _ _ δ _ _ _ (Tropic.spot_intro qq5 qq13 8 qq12 19 rfl rfl) qq27
                                                   have qq29 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) qq28 2
                                                   have qq30 := Tropic.spot_intro qq5 qq13 10 (Tropic.Op.sub qq5 2 (Scale.v g)) 19 rfl rfl
                                                   have qq31 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 2 (Scale.v g))) (Tropic.Op.leSub qq5 2 (Scale.v g)) (Scale.two_le g)
                                                   have qq32 := Tropic.Lin.plus _ _ _ _ _ qq29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ δ _ _ _ qq30 qq31)
                                                   have qq34 := fun (qq22 : ¬Tropic.Promo qq5 true δ (Scale.v g)) => have qq26 := (Tropic.Lin.plus _ _ _ _ _ qq25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))
                                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq21 qq22) :); (Tropic.Lin.finish qq5 qq13 true δ true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro qq5 qq13 9 δ 19 rfl rfl) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1) (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) 2)
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))
                                                                                                          (Tropic.Lin.plus _ _ _ _ _ qq26 _ qq32) 1 (@Tropic.checked qq5 qq13 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq5
                                                     (Tropic.Step.zero qq5) δ) d0) :)
                                                   have qq35 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq34)
                                                   have qq40 := fun (qq36 : Tropic.Good qq5 false false δ) => have qq37 := (Iff.mpr (Tropic.Step.inv_good qq5 δ (δ⁻¹) rfl false false) qq36 :); have qq38 := (Iff.mp (Tropic.Step.inv_good qq5 δ
                                                     (δ⁻¹) rfl true true) (Tropic.Step.of_zero qq5 (δ⁻¹) true qq37) :); (@Iff.mp (0 < δ) (¬Tropic.Good qq5 true true δ) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) δ) d0 qq38 :)
                                                   have qq41 := Tropic.Mag.weak _ _ _ _ _ _ qq21 _ _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) hG (Tropic.Step.cmp_link _ qq20 _ _ qq35 qq40) (Tropic.Mag.rootMark qq5 (Scale.v G))
                                                   have qq53 := fun (qq51 : ¬Tropic.Good qq5 true false δ⁻¹) => @Iff.mp (0 < δ) (¬Tropic.Good qq5 true true δ) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) δ) d0 (@Iff.mp _ _
                                                     (Tropic.Step.inv_good qq5 δ (δ⁻¹) rfl true true) (@Tropic.Step.sign_cover qq5 _ qq51))
                                                   have qq54 := Iff.mp (Tropic.Step.inv_good qq5 δ (δ⁻¹) rfl true false) (Classical.byContradiction qq53)
                                                   have qq55 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (Tropic.spot_intro qq5 qq13 9 δ 19 rfl rfl) qq54
                                                   have qq68 := Tropic.spot_intro qq5 qq13 6 ((b - a) / δ) 19 rfl rfl
                                                   have qq69 := Tropic.spot_intro qq5 qq13 12 (Tropic.Op.sub qq5 qq2 ((b - a) / δ + 1)) 19 rfl rfl
                                                   have qq70 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 qq2 ((b - a) / δ + 1))) (Tropic.Op.leSub qq5 qq2 ((b - a) / δ + 1)) lim
                                                   have qq86 := fun (qq84 : Tropic.Good qq5 false false qq10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq84)
                                                   have qq101 := Tropic.checked qq5 qq13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))))) 19 rfl rfl
                                                   have qq103 := fun (qq1 : ¬Scale.Mod G qq2) => have qq44 := (fun (qq19 : Tropic.Cmp qq5 qq20 qq2 δ) => have qq42 := (Tropic.Mag.plus _ _ _ _ qq41 _ (@Tropic.Mag.plus qq5 qq13 _ _
                                                     (@Tropic.Mag.weak qq5 qq13 _ qq20 δ _ (Tropic.spot_intro qq5 qq13 9 δ 19 rfl rfl) _ _ qq21 qq35 qq40 (@Tropic.Mag.twoMark qq5 _)) _ (@Tropic.Mag.weak qq5 qq13 _ qq20 qq2 _
                                                     (Tropic.spot_intro qq5 qq13 3 qq2 19 rfl rfl) δ _ (Tropic.spot_intro qq5 qq13 9 δ 19 rfl rfl) qq19 (@Tropic.Step.cmp_z qq5 _ qq2 qq8 qq1) (@Tropic.Mag.twoMark qq5 _))) :);
                                                     have qq43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 3 qq2 19 rfl rfl) qq1 qq9 _ qq42
                                                     (@Tropic.checked qq5 qq13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq43 :) :); have qq45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq13 9 δ 19 rfl rfl) qq44 :);
                                                     have qq46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq2 _ qq18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) qq45 :); have qq66 := (fun
                                                     (qq47 : Tropic.Cmp qq5 qq20 qq2 qq12) => have qq48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 3 qq2 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 8 qq12 19 rfl rfl) qq47
                                                     (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1) (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq60 := (fun (qq58 : Tropic.Good qq5 true false qq12) => Tropic.Step.cmp_link _ _ _ _ qq47
                                                     (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1) (Tropic.Step.sign_zero _ _ qq58 qq27) :); have qq62 := (fun (qq49 : ¬Tropic.Cmp qq5 qq20 qq12 qq8) =>
                                                     have qq50 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) qq49 :); have qq56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 19 1))) qq50 (Tropic.Pack.spot (Nat.pow 19 9)) qq55 :); have qq57 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq13 _ qq12 _ (@Tropic.Lin.radd qq5 qq13 qq12 _
                                                     (Tropic.spot_intro qq5 qq13 8 qq12 19 rfl rfl) qq8 _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) δ _ (Tropic.spot_intro qq5 qq13 9 δ 19 rfl rfl)
                                                     (@Tropic.Op.subRow qq5 δ qq8))) _ qq56 :); (Tropic.Lin.finish qq5 qq13 true qq12 false (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro qq5 qq13 8 qq12 19 rfl rfl) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.spot (Nat.pow 19 9)))) qq57 0 (@Tropic.checked qq5 qq13 _ 19 rfl rfl) qq60 :) :);
                                                     have qq63 := (Tropic.Step.cmp_link _ _ _ _ qq47 (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1) :); have qq64 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro qq5 qq13 8 qq12 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) (Classical.byContradiction qq62) qq63 (Tropic.Mag.twoMark qq5 (Scale.v G)) :);
                                                     have qq65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 3 qq2 19 rfl rfl) qq1 qq9 _
                                                     (Tropic.Mag.plus _ _ _ _ qq48 _ qq64) (@Tropic.checked qq5 qq13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq65 :) :); have qq67 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                     (Tropic.spot_intro qq5 qq13 8 qq12 19 rfl rfl) qq66 :); have qq76 := (fun (qq73 : Tropic.Good qq5 true true qq2) => have qq74 := (Tropic.Step.sign_zero qq5 qq2 (trop_hnatCast n) qq73 :);
                                                     (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1 qq74 :) :); have qq78 := (fun (qq17 : ¬Tropic.Promo qq5 true qq2 ((b - a) / δ)) => have qq71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq68 qq17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ qq69 qq70) :);
                                                     have qq72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) qq67 _ qq71 :); (Tropic.Lin.finish qq5 qq13 true qq2 true (Tropic.Pack.spot (Nat.pow 19 3))
                                                     (Tropic.spot_intro qq5 qq13 3 qq2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                                                     (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                                     (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot
                                                     (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))))) (Tropic.Lin.plus _ _ _ _ _ qq46 _ qq72) 0
                                                     (@Tropic.checked qq5 qq13 _ 19 rfl rfl) qq76 :) :); have qq79 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq78) :); have qq82 := (fun (qq16 : Tropic.Good qq5 false false
                                                     (b - a)) => have qq80 := (Tropic.Step.prod_left qq5 (b - a) (δ⁻¹) ((b - a) / δ) (Tropic.Op.divRow qq5 (b - a) δ) qq16 :); (Tropic.Step.cmp_link _ qq20 _ _ qq79 (Tropic.Step.cmp_z qq5
                                                     (Scale.v G) qq2 qq8 qq1) qq80 :) :); have qq91 := (Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq5 qq13 3 qq2 19 rfl rfl) _ _ qq68 qq79 (Tropic.Step.cmp_z qq5
                                                     (Scale.v G) qq2 qq8 qq1) (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq92 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 qq13 _ _ (@Tropic.Mag.ofMul qq5 qq13 _ _
                                                     (Tropic.spot_intro qq5 qq13 4 (b - a) 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 5 (δ⁻¹) 19 rfl rfl) _ _ qq68 (Tropic.Op.divRow qq5 (b - a) δ) (@Tropic.Step.cmp_link qq5 qq20 qq2 _ qq79
                                                     (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1)))) _ qq91 :); have qq95 := (fun (qq83 : Tropic.Cmp qq5 qq20 qq10 qq8) => have qq87 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro qq5 qq13 0 qq10 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) qq83 qq86 (Tropic.Mag.twoMark qq5 (Scale.v G)) :);
                                                     have qq88 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq5 qq13 0 qq10 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq15 _ qq87) (@Tropic.checked qq5 qq13 _ 19 rfl rfl) :);
                                                     have qq89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 4 (b - a) 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) hb qq82 qq88 :);
                                                     have qq90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 5 (δ⁻¹) 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) dm qq7 qq88 :);
                                                     have qq93 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq15 _ qq89) _ (Tropic.Mag.plus _ _ _ _ qq90 _ qq92) :); have qq94 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                     (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 3 qq2 19 rfl rfl) qq1 qq9 _ qq93 (@Tropic.checked qq5 qq13 _ 19 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ qq94 :) :); have qq96 := (Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq5 qq13 0 qq10 19 rfl rfl) _ _ qq21 (Tropic.Step.cost_ub _ _ qq95) qq86
                                                     (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq97 := (Tropic.Mag.plus _ _ _ _ qq15 _ (Tropic.Mag.plus _ _ _ _ qq41 _ qq96) :); have qq98 := (Tropic.Mag.forceMark _ _ _ _ _
                                                     (Tropic.spot_intro qq5 qq13 0 qq10 19 rfl rfl) _ qq97 (@Tropic.checked qq5 qq13 _ 19 rfl rfl) :); have qq99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 4
                                                     (b - a) 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) hb qq82 qq98 :); have qq100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq15 _ qq99) _
                                                     (@Tropic.Mag.plus qq5 qq13 _ _ (@Tropic.Mag.weak qq5 qq13 _ _ _ _ (Tropic.spot_intro qq5 qq13 5 (δ⁻¹) 19 rfl rfl) qq8 _
                                                     (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) dm qq7 qq98) _ qq92) :); have qq102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 1 qq8 19 rfl rfl) _ _
                                                     (Tropic.spot_intro qq5 qq13 3 qq2 19 rfl rfl) qq1 qq9 _ qq100 qq101 :); (Tropic.Mag.finish _ _ qq102 :)
                                                   exact Classical.byContradiction qq103))
  have l : Legal (fun x => f a (t x) - G.res (2*ε*(t x-a))) := by
    have m (x) : G.Mod (2*ε*(t x-a)) := by (set_option backward.isDefEq.respectTransparency false in
                                            have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let qq3 := 2 * ε
                                            let qq4 := ieval t x - a
                                            let qq5 := qq3 * qq4
                                            have qq7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let qq8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq7 }
                                            let qq9 := Tropic.Step.two qq8
                                            let qq10 := Tropic.Step.one qq8
                                            let qq12 := Tropic.Step.zero qq8
                                            have qq14 := fun (qq11 : Tropic.Good qq8 false false δ⁻¹) => @Iff.mp (0 < δ) (¬Tropic.Good qq8 true true δ) (Tropic.Op.ltNot qq8 qq12 δ) d0 (@Iff.mp _ _ (@Tropic.Step.inv_good qq8 δ _ rfl _ _)
                                              (@Tropic.Step.of_zero qq8 _ _ qq11))
                                            have qq15 := Tropic.Step.cmp_link qq8 (Scale.v g) (δ⁻¹) qq10 dm qq14
                                            let qq16 := Tropic.Op.sub qq8 ε qq10
                                            let qq17 := Tropic.Op.sub qq8 (ieval t x) b
                                            let qq18 := Tropic.Step.cost qq8 (Scale.v g)
                                            let qq19 : (Tropic.Basis qq8) := { base := 15, env := Tropic.fork qq8 7 (Tropic.fork qq8 3 (Tropic.fork qq8 1 (Tropic.fork qq8 0 (fun h => qq10) fun h => qq3) (Tropic.fork qq8 2 (fun h => qq16)
                                                                                 fun h => Tropic.Op.sub qq8 a (ieval t x))) (Tropic.fork qq8 5 (Tropic.fork qq8 4 (fun h => ieval t x) fun h => a) (Tropic.fork qq8 6 (fun h => qq17) fun h =>
                                                                                 b))) (Tropic.fork qq8 11 (Tropic.fork qq8 9 (Tropic.fork qq8 8 (fun h => b - a) fun h => qq18) (Tropic.fork qq8 10 (fun h => qq5) fun h => qq4))
                                              (Tropic.fork qq8 13 (Tropic.fork qq8 12 (fun h => Scale.v g) fun h => 2) (Tropic.fork qq8 14 (fun h => Tropic.Op.sub qq8 2 (Scale.v g)) fun h => ε))) }
                                            have qq20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl)
                                            have qq21 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq20)
                                            have qq24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq19 _ (@Tropic.Lin.radd qq8 qq19 qq4 _ (Tropic.spot_intro qq8 qq19 11 qq4 15 rfl rfl) a _
                                              (@Tropic.spot_intro qq8 qq19 5 a 15 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq19 4 _ 15 rfl rfl) (@Tropic.Op.subRow qq8 _ a))) _ (@Tropic.Lin.rzPlus qq8 qq19 _ (@Tropic.Lin.radd qq8 qq19 qq17 _
                                              (@Tropic.spot_intro qq8 qq19 6 qq17 15 rfl rfl) b _ (@Tropic.spot_intro qq8 qq19 7 b 15 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq19 4 _ 15 rfl rfl) (@Tropic.Op.subRow qq8 _ b)) _
                                              (@Tropic.Lin.radd qq8 qq19 _ _ (Tropic.spot_intro qq8 qq19 8 (b - a) 15 rfl rfl) a _ (@Tropic.spot_intro qq8 qq19 5 a 15 rfl rfl) b _ (@Tropic.spot_intro qq8 qq19 7 b 15 rfl rfl)
                                              (@Tropic.Op.subRow qq8 b a)))
                                            have qq27 := Tropic.spot_intro qq8 qq19 3 (Tropic.Op.sub qq8 a (ieval t x)) 15 rfl rfl
                                            have qq28 := Tropic.spot_intro qq8 qq19 4 (ieval t x) 15 rfl rfl
                                            have qq29 := Tropic.Lin.radd _ _ _ _ qq27 _ _ qq28 _ _ (Tropic.spot_intro qq8 qq19 5 a 15 rfl rfl) (Tropic.Op.subRow qq8 a (ieval t x))
                                            have qq30 := Tropic.Lin.rzPlus _ _ _ qq29 _ (@Tropic.Lin.rzPlus qq8 qq19 _ (@Tropic.Lin.radd qq8 qq19 qq17 _ (Tropic.spot_intro qq8 qq19 6 qq17 15 rfl rfl) b _
                                              (@Tropic.spot_intro qq8 qq19 7 b 15 rfl rfl) _ _ qq28 (@Tropic.Op.subRow qq8 _ b)) _ (@Tropic.Lin.radd qq8 qq19 _ _ (Tropic.spot_intro qq8 qq19 8 (b - a) 15 rfl rfl) a _
                                              (Tropic.spot_intro qq8 qq19 5 a 15 rfl rfl) b _ (@Tropic.spot_intro qq8 qq19 7 b 15 rfl rfl) (@Tropic.Op.subRow qq8 b a)))
                                            have qq31 := @Iff.mp _ (Tropic.Good qq8 true true (Tropic.Op.sub qq8 a (ieval t x))) (Tropic.Op.leSub qq8 a (ieval t x)) (And.left (bounds x))
                                            have qq45 := Tropic.spot_intro qq8 qq19 12 (Scale.v g) 15 rfl rfl
                                            have qq47 := Tropic.Lin.ofZero _ _ true qq10 _ (@Tropic.Lin.rzPlus qq8 qq19 _ (@Tropic.Lin.rscale qq8 qq19 _ _ (@Tropic.spot_intro qq8 qq19 13 _ 15 rfl rfl) qq10 _
                                              (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) 1 2 (@Tropic.Op.castRow qq8 2)) _ (@Tropic.Lin.radd qq8 qq19 _ _ (@Tropic.spot_intro qq8 qq19 14 _ 15 rfl rfl) _ _ qq45 _ _
                                              (@Tropic.spot_intro qq8 qq19 13 _ 15 rfl rfl) (@Tropic.Op.subRow qq8 _ _)))
                                            have qq48 := Tropic.spot_intro qq8 qq19 14 (Tropic.Op.sub qq8 2 (Scale.v g)) 15 rfl rfl
                                            have qq49 := @Iff.mp _ (Tropic.Good qq8 true true (Tropic.Op.sub qq8 2 (Scale.v g))) (Tropic.Op.leSub qq8 2 (Scale.v g)) (Scale.two_le g)
                                            have qq52 := fun (qq46 : ¬Tropic.Promo qq8 true qq10 (Scale.v g)) => have qq50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))
                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq45 qq46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ qq48 qq49) :);
                                              (Tropic.Lin.finish qq8 qq19 true qq10 true (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Lin.plus _ _ _ _ _ qq47 _ qq50) 1 (@Tropic.checked qq8 qq19 _ 15 rfl rfl) (Tropic.Step.pos_one qq8) :)
                                            have qq53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq52)
                                            have qq54 := Tropic.Mag.weak _ _ _ _ _ _ qq45 _ _ (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) hG (Tropic.Step.cmp_link _ qq9 _ _ qq53 qq15) (Tropic.Mag.rootMark qq8 (Scale.v G))
                                            have qq58 := fun (qq56 : Tropic.Good qq8 false false qq18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq56)
                                            have qq99 := Tropic.Op.scaleMul qq8 2 ε qq3 1 2 rfl (Tropic.Op.castRow qq8 2)
                                            have qq100 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq8 qq19 1 qq3 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq19 15 ε 15 rfl rfl) _ _ qq99
                                            have qq101 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq100) _ (@Tropic.Lin.rzTimes qq8 qq19 _ (@Tropic.Lin.radd qq8 qq19 qq16 _ (Tropic.spot_intro qq8 qq19 2 qq16 15 rfl rfl) qq10 _
                                              (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) ε _ (Tropic.spot_intro qq8 qq19 15 ε 15 rfl rfl) (@Tropic.Op.subRow qq8 ε qq10)) 2)
                                            have qq114 := fun (qq112 : ¬Tropic.Good qq8 true false ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good qq8 true true ε) (Tropic.Op.ltNot qq8 qq12 ε) p (@Iff.mp _ _ (@Tropic.Step.inv_good qq8 ε _ rfl _ _)
                                              (@Tropic.Step.sign_cover qq8 _ qq112))
                                            have qq115 := Iff.mp (Tropic.Step.inv_good qq8 ε (ε⁻¹) rfl true false) (Classical.byContradiction qq114)
                                            have qq116 := Tropic.Lin.ofGood _ _ _ qq16 _ _ _ (Tropic.spot_intro qq8 qq19 15 ε 15 rfl rfl) qq115
                                            have qq128 := fun (qq1 : ¬Scale.Mod G qq5) => have qq22 := (Tropic.Mag.plus _ _ _ _ qq21 _ (@Tropic.Mag.ofUnit qq8 qq19 _ _ (@Tropic.Mag.ofMul qq8 qq19 qq3 _
                                              (@Tropic.spot_intro qq8 qq19 1 qq3 15 rfl rfl) qq4 _ (@Tropic.spot_intro qq8 qq19 11 qq4 15 rfl rfl) qq5 _ (@Tropic.spot_intro qq8 qq19 10 qq5 15 rfl rfl) rfl
                                              (@Tropic.Step.cmp_z qq8 _ qq5 qq10 qq1))) :); have qq38 := (fun (qq36 : Tropic.Good qq8 false false qq4) => Tropic.Step.cmp_z qq8 (Scale.v G) qq5 qq10 qq1
                                              (Tropic.Step.prod_right qq8 qq3 qq4 qq5 rfl qq36) :); have qq65 := (fun (qq63 : Tropic.Good qq8 false false qq3) => Tropic.Step.cmp_z qq8 (Scale.v G) qq5 qq10 qq1
                                              (Tropic.Step.prod_left qq8 qq3 qq4 qq5 rfl qq63) :); have qq97 := (fun (qq6 : Tropic.Cmp qq8 qq9 qq3 qq10) => have qq66 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro qq8 qq19 1 qq3 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) qq6 qq65 (Tropic.Mag.twoMark qq8 (Scale.v G)) :); have qq78 := (fun
                                              (qq25 : Tropic.Cmp qq8 qq9 qq4 qq17) => have qq40 := (fun (qq35 : Tropic.Good qq8 true false qq17) => have qq39 := (Tropic.Step.sign_zero _ _ qq35 (@Iff.mp _ _ (@Tropic.Op.leSub qq8 _ b)
                                              (@And.right _ _ (bounds x))) :); (Tropic.Step.cmp_link _ _ _ _ qq25 qq38 qq39 :) :); have qq42 := (fun (qq26 : ¬Tropic.Promo qq8 true qq17 (b - a)) =>
                                              have qq32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq19 8 (b - a) 15 rfl rfl) qq26 :); have qq33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ qq17 _ _ _ qq27 qq31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) qq32 :); have qq34 := (Tropic.Lin.plus _ _ _ _ _
                                              (Tropic.Lin.ofZero _ _ true qq17 _ qq30) _ qq33 :); (Tropic.Lin.finish qq8 qq19 true qq17 false (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro qq8 qq19 6 qq17 15 rfl rfl) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) qq34 0 (@Tropic.checked qq8 qq19 _ 15 rfl rfl) qq40 :) :); have qq43 := (Tropic.Step.promo_cmp _ _ _ _
                                              (Classical.byContradiction qq42) :); have qq44 := (Tropic.Step.cmp_link _ qq9 _ _ qq43 (Tropic.Step.cmp_link _ _ _ _ qq25 qq38) :); have qq67 := (Tropic.Mag.plus _ _ _ _ qq66 _
                                              (@Tropic.Mag.plus qq8 qq19 _ _ (@Tropic.Mag.weak qq8 qq19 _ qq9 qq4 _ (Tropic.spot_intro qq8 qq19 11 qq4 15 rfl rfl) qq17 _ (Tropic.spot_intro qq8 qq19 6 qq17 15 rfl rfl) qq25 qq38
                                              (Tropic.Mag.twoMark qq8 (Scale.v G))) _ (@Tropic.Mag.weak qq8 qq19 _ qq9 qq17 _ (Tropic.spot_intro qq8 qq19 6 qq17 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq19 8 (b - a) 15 rfl rfl) qq43
                                              (Tropic.Step.cmp_link _ _ _ _ qq25 qq38) (Tropic.Mag.twoMark qq8 (Scale.v G)))) :); have qq70 := (fun (qq55 : Tropic.Cmp qq8 qq9 qq18 qq10) => have qq59 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro qq8 qq19 9 qq18 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) qq55 qq58 (Tropic.Mag.twoMark qq8 (Scale.v G)) :); have qq60 := (Tropic.Mag.forceMark _ _ _ _ _
                                              (Tropic.spot_intro qq8 qq19 9 qq18 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq21 _ qq59) (@Tropic.checked qq8 qq19 _ 15 rfl rfl) :); have qq61 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro qq8 qq19 8 (b - a) 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) hb qq44 qq60 :); have qq62 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq8 qq19 _ _
                                              (@Tropic.Mag.ofMul qq8 qq19 qq3 _ (@Tropic.spot_intro qq8 qq19 1 qq3 15 rfl rfl) qq4 _ (Tropic.spot_intro qq8 qq19 11 qq4 15 rfl rfl) qq5 _ (Tropic.spot_intro qq8 qq19 10 qq5 15 rfl rfl) rfl
                                              (@Tropic.Step.cmp_z qq8 _ qq5 qq10 qq1))) _ qq61 :); have qq68 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq21 _ qq62) _ qq67 :); have qq69 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                              (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq19 10 qq5 15 rfl rfl) qq1 qq15 _ qq68 (@Tropic.checked qq8 qq19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq69 :) :);
                                              have qq71 := (Tropic.Mag.weak _ _ _ qq9 _ _ (Tropic.spot_intro qq8 qq19 9 qq18 15 rfl rfl) _ _ qq45 (Tropic.Step.cost_ub _ _ qq70) qq58 (Tropic.Mag.twoMark qq8 (Scale.v G)) :);
                                              have qq72 := (Tropic.Mag.plus _ _ _ _ qq21 _ (Tropic.Mag.plus _ _ _ _ qq54 _ qq71) :); have qq73 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq8 qq19 9 qq18 15 rfl rfl) _ qq72
                                              (@Tropic.checked qq8 qq19 _ 15 rfl rfl) :); have qq74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq19 8 (b - a) 15 rfl rfl) _ _
                                              (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) hb qq44 qq73 :); have qq75 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq8 qq19 _ _ (@Tropic.Mag.ofMul qq8 qq19 qq3 _
                                              (@Tropic.spot_intro qq8 qq19 1 qq3 15 rfl rfl) qq4 _ (Tropic.spot_intro qq8 qq19 11 qq4 15 rfl rfl) qq5 _ (Tropic.spot_intro qq8 qq19 10 qq5 15 rfl rfl) rfl
                                              (@Tropic.Step.cmp_z qq8 _ qq5 qq10 qq1))) _ qq74 :); have qq76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq21 _ qq75) _ qq67 :); have qq77 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                              (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq19 10 qq5 15 rfl rfl) qq1 qq15 _ qq76 (@Tropic.checked qq8 qq19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq77 :) :);
                                              have qq79 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq8 qq19 6 qq17 15 rfl rfl) qq78 :); have qq84 := (fun (qq23 : ¬Tropic.Cmp qq8 qq9 qq4 (b - a)) =>
                                              have qq80 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq8 qq19 8 (b - a) 15 rfl rfl) qq23 :); have qq81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 15 6))) qq79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) qq80 :); have qq82 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq4 _ qq24) _ qq81 :);
                                              (Tropic.Lin.finish qq8 qq19 false qq4 true (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.spot_intro qq8 qq19 11 qq4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) qq82 0 (@Tropic.checked qq8 qq19 _ 15 rfl rfl) qq38 :) :); have qq85 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction qq84) qq38 :); have qq90 := (fun (qq86 : Tropic.Cmp qq8 qq9 qq18 qq10) => have qq87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq19 8
                                              (b - a) 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) hb qq85 (@Tropic.Mag.forceMark qq8 qq19 _ _ _ (Tropic.spot_intro qq8 qq19 9 qq18 15 rfl rfl) _
                                              (@Tropic.Mag.plus qq8 qq19 _ _ qq21 _ (@Tropic.Mag.weak qq8 qq19 _ qq9 qq18 _ (Tropic.spot_intro qq8 qq19 9 qq18 15 rfl rfl) qq10 _ (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) qq86 qq58
                                              (Tropic.Mag.twoMark qq8 (Scale.v G)))) (@Tropic.checked qq8 qq19 _ 15 rfl rfl)) :); have qq88 := (Tropic.Mag.plus _ _ _ _ qq87 _ (@Tropic.Mag.plus qq8 qq19 _ _ qq66 _
                                              (@Tropic.Mag.weak qq8 qq19 _ qq9 qq4 _ (Tropic.spot_intro qq8 qq19 11 qq4 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq19 8 (b - a) 15 rfl rfl) (Classical.byContradiction qq84) qq38
                                              (Tropic.Mag.twoMark qq8 (Scale.v G)))) :); have qq89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) _ _
                                              (Tropic.spot_intro qq8 qq19 10 qq5 15 rfl rfl) qq1 qq15 _ (Tropic.Mag.plus _ _ _ _ qq22 _ qq88) (@Tropic.checked qq8 qq19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq89 :) :);
                                              have qq91 := (Tropic.Mag.weak _ _ _ qq9 _ _ (Tropic.spot_intro qq8 qq19 9 qq18 15 rfl rfl) _ _ qq45 (Tropic.Step.cost_ub _ _ qq90) qq58 (Tropic.Mag.twoMark qq8 (Scale.v G)) :);
                                              have qq92 := (Tropic.Mag.plus _ _ _ _ qq21 _ (Tropic.Mag.plus _ _ _ _ qq54 _ qq91) :); have qq93 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq8 qq19 9 qq18 15 rfl rfl) _ qq92
                                              (@Tropic.checked qq8 qq19 _ 15 rfl rfl) :); have qq94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq19 8 (b - a) 15 rfl rfl) _ _
                                              (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) hb qq85 qq93 :); have qq95 := (Tropic.Mag.plus _ _ _ _ qq94 _ (@Tropic.Mag.plus qq8 qq19 _ _ qq66 _ (@Tropic.Mag.weak qq8 qq19 _ qq9 qq4 _
                                              (Tropic.spot_intro qq8 qq19 11 qq4 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq19 8 (b - a) 15 rfl rfl) (Classical.byContradiction qq84) qq38 (Tropic.Mag.twoMark qq8 (Scale.v G)))) :);
                                              have qq96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq8 _ 0 qq10 15 rfl rfl) _ _ (@Tropic.spot_intro qq8 _ 10 qq5 15 rfl rfl) qq1 qq15 _ (Tropic.Mag.plus _ _ _ _ qq22 _ qq95)
                                              (@Tropic.checked qq8 qq19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq96 :) :); have qq102 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) qq97 :);
                                              have qq103 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) qq102 2 :); have qq108 := (fun (qq98 : ¬Tropic.Cmp qq8 qq9 qq3 qq16) =>
                                              have qq104 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq8 qq19 2 qq16 15 rfl rfl) qq98 :); have qq105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 15 2))) qq104 2 :); have qq106 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq3 _ qq101) _ (Tropic.Lin.plus _ _ _ _ _ qq103 _ qq105) :);
                                              (Tropic.Lin.finish qq8 qq19 false qq3 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro qq8 qq19 1 qq3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 15)) 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 15 0))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) 2))) qq106 0 (@Tropic.checked qq8 qq19 _ 15 rfl rfl) qq65 :) :);
                                              have qq109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq19 1 qq3 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq19 2 qq16 15 rfl rfl) (Classical.byContradiction qq108) qq65
                                              (Tropic.Mag.rootMark qq8 qq9) :); have qq122 := (fun (qq119 : Tropic.Good qq8 true false qq16) => have qq120 := (Tropic.Step.sign_zero _ _ qq119 (@Iff.mp _ _ (@Tropic.Op.leSub qq8 ε qq10) q) :);
                                              (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq108) qq65 qq120 :) :); have qq124 := (fun (qq110 : ¬Tropic.Cmp qq8 qq9 qq16 qq10) =>
                                              have qq111 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) qq110 :); have qq117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 15 0))) qq111 (Tropic.Pack.spot (Nat.pow 15 15)) qq116 :); have qq118 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq8 qq19 _ qq16 _ (@Tropic.Lin.radd qq8 qq19 qq16 _
                                              (Tropic.spot_intro qq8 qq19 2 qq16 15 rfl rfl) qq10 _ (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) ε _ (Tropic.spot_intro qq8 qq19 15 ε 15 rfl rfl) (@Tropic.Op.subRow qq8 ε qq10))) _ qq117 :);
                                              (Tropic.Lin.finish qq8 qq19 true qq16 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro qq8 qq19 2 qq16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
                                              (Tropic.Pack.spot (Nat.pow 15 15)))) qq118 0 (@Tropic.checked qq8 qq19 _ 15 rfl rfl) qq122 :) :); have qq125 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq108) qq65 :);
                                              have qq126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq19 2 qq16 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq19 0 qq10 15 rfl rfl) (Classical.byContradiction qq124) qq125
                                              (Tropic.Mag.rootMark qq8 qq9) :); have qq127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 qq3 15 rfl rfl) qq97 qq15 _
                                              (Tropic.Mag.plus _ _ _ _ qq109 _ qq126) (@Tropic.checked qq8 qq19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq127 :)
                                            exact Classical.byContradiction qq128)
    change Legal (fun x => f a (t x) - G.res' _ (m x))
    exact fun I =>
            plot_fun fun J r x a_1 =>
              Plot.app
                (Plot.app (Scale.legal_sub J) (Plot.app (lf J) (Plot.app (legal_ieval_const t J) ‹Plot x›)))
                (Plot.app
                  (Plot.app (Scale.legal_res' J)
                    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ)
                      (fun ρ => ρ.1.2 * ρ.2)
                      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                        (legal_auto
                          (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (2 * ε)) J)
                        (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ)
                          (fun ρ => ρ.1.2 - ρ.2)
                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J)
                              (Plot.app (legal_ieval_const t J) ‹Plot x›))
                            (legal_auto a J))))))
                  (plot_proof fun i => m (x i)))
  obtain ⟨z,hz⟩ := l.exists_max
  let y := t z
  obtain ⟨ya,yb⟩ := bounds z
  have maxe (x : ℝˢ) (xt : ∃ i, t i = x) :
      (f a x).val - 2*ε*(x-a) ≤ₐ[g.v] (f a y).val - 2*ε*(y-a) := by
    obtain ⟨i,e⟩ := xt
    obtain ⟨ax,xb⟩ : a ≤ x ∧ x ≤ b := e ▸ bounds i
    specialize hz i
    rw [e] at hz
    dsimp [y]
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq3 := 2 * ε
     let qq4 := x - a
     let qq5 := qq3 * qq4
     let qq6 := Scale.R.val (f a x) - qq5
     let qq7 := ieval t z
     let qq8 := Scale.R.val (f a qq7)
     let qq9 := qq7 - a
     let qq10 := qq3 * qq9
     let qq11 := qq8 - qq10
     have qq12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq12 }
     let qq14 := Tropic.Op.sub qq13 a qq7
     let qq15 := b - a
     let qq16 := Tropic.Op.sub qq13 qq7 b
     let qq17 := Tropic.Step.cost qq13 (Scale.v g)
     let qq18 := Tropic.Step.one qq13
     let qq19 := Scale.res G qq10
     let qq20 := Scale.R.val qq19
     let qq21 := qq10 - qq20
     let qq22 := qq6 - qq11
     let qq23 := max qq22 0
     let qq24 := Tropic.Step.zero qq13
     let qq25 := Tropic.Op.sub qq13 qq23 qq24
     let qq26 := Scale.res G qq5
     let qq27 := Scale.R.val qq26
     let qq28 := Tropic.Op.sub qq13 (Scale.R.val (f a x) - qq27) (qq8 - qq20)
     let qq29 := qq5 - qq27
     let qq30 := Tropic.Op.sub qq13 a x
     let qq31 := Tropic.Op.sub qq13 x b
     let qq32 := qq3 * qq15
     let qq33 := Scale.R.val (f a b)
     have qq34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let qq35 := Tropic.Op.sub qq13 (4 * ε + qq32) qq33
     let qq36 := Tropic.Op.sub qq13 δ qq18
     let qq37 := Tropic.Op.sub qq13 2 (Scale.v g)
     let qq38 : (Tropic.Basis qq13) := { base := 37, env := Tropic.fork qq13 20 (Tropic.fork qq13 9 (Tropic.fork qq13 4 (Tropic.fork qq13 1 (Tropic.fork qq13 0 (fun h => qq9) fun h => a) (Tropic.fork qq13 2 (fun h => qq7)
                                           (Tropic.fork qq13 3 (fun h => qq14) fun h => qq3))) (Tropic.fork qq13 6 (Tropic.fork qq13 5 (fun h => ε) fun h => qq15) (Tropic.fork qq13 7 (fun h => b) (Tropic.fork qq13 8 (fun h => qq16) fun h =>
                                           qq17)))) (Tropic.fork qq13 14 (Tropic.fork qq13 11 (Tropic.fork qq13 10 (fun h => qq18) fun h => qq21) (Tropic.fork qq13 12 (fun h => qq23) (Tropic.fork qq13 13 (fun h => qq25) fun h => qq6)))
                                           (Tropic.fork qq13 17 (Tropic.fork qq13 15 (fun h => qq5) (Tropic.fork qq13 16 (fun h => Scale.R.val (f a x)) fun h => qq11)) (Tropic.fork qq13 18 (fun h => qq10) (Tropic.fork qq13 19 (fun h => qq8)
                                           fun h => qq22))))) (Tropic.fork qq13 31 (Tropic.fork qq13 25 (Tropic.fork qq13 22 (Tropic.fork qq13 21 (fun h => Tropic.Op.sub qq13 qq23 qq22) fun h => qq24) (Tropic.fork qq13 23 (fun h =>
       Scale.R.val (f a x) - qq27) (Tropic.fork qq13 24 (fun h => qq27) fun h => qq8 - qq20))) (Tropic.fork qq13 28 (Tropic.fork qq13 26 (fun h => qq20) (Tropic.fork qq13 27 (fun h => qq28) fun h => qq29)) (Tropic.fork qq13 29 (fun h =>
       qq4) (Tropic.fork qq13 30 (fun h => x) fun h => qq30)))) (Tropic.fork qq13 36 (Tropic.fork qq13 33 (Tropic.fork qq13 32 (fun h => qq31) fun h => qq32) (Tropic.fork qq13 34 (fun h => qq33) (Tropic.fork qq13 35 (fun h => 4 * ε)
       fun h => 4 * ε + qq32))) (Tropic.fork qq13 39 (Tropic.fork qq13 37 (fun h => qq35) (Tropic.fork qq13 38 (fun h => Scale.v g) fun h => 2)) (Tropic.fork qq13 40 (fun h => qq36) (Tropic.fork qq13 41 (fun h => δ) fun h => qq37))))) }
     have qq39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq9 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 a 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq7 37 rfl rfl) (Tropic.Op.subRow qq13 qq7 a)
     have qq40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq14 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq7 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 a 37 rfl rfl) (Tropic.Op.subRow qq13 a qq7)
     have qq41 := Tropic.Lin.ofZero _ _ true qq9 _ (Tropic.Lin.rzPlus _ _ _ qq39 _ qq40)
     have qq42 := @Iff.mp _ (Tropic.Good qq13 true true qq14) (Tropic.Op.leSub qq13 a qq7) ya
     have qq43 := Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq13 qq38 3 qq14 37 rfl rfl) qq42
     have qq44 := Tropic.Lin.plus _ _ _ _ _ qq41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))) qq43
     have qq49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 17 qq11 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 18 qq10 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 19 qq8 37 rfl rfl) (Tropic.Op.subRow qq13 qq8 qq10)
     have qq50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq6 _ (@Tropic.spot_intro qq13 qq38 14 qq6 37 rfl rfl) qq5 _ (@Tropic.spot_intro qq13 qq38 15 qq5 37 rfl rfl) _ _
       (@Tropic.spot_intro qq13 qq38 16 _ 37 rfl rfl) (@Tropic.Op.subRow qq13 _ qq5))) _ qq49
     have qq51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 21 _ 37 rfl rfl) qq22 _ (@Tropic.spot_intro qq13 qq38 20 qq22 37 rfl rfl) qq23 _ (@Tropic.spot_intro qq13 qq38 12 qq23 37 rfl rfl)
       (@Tropic.Op.subRow qq13 qq23 qq22)) _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq25 _ (Tropic.spot_intro qq13 qq38 13 qq25 37 rfl rfl) qq24 _ (@Tropic.spot_intro qq13 qq38 22 qq24 37 rfl rfl) qq23 _
       (@Tropic.spot_intro qq13 qq38 12 qq23 37 rfl rfl) (@Tropic.Op.subRow qq13 qq23 qq24)))
     have qq52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq22 _ (@Tropic.spot_intro qq13 qq38 20 qq22 37 rfl rfl) qq11 _ (Tropic.spot_intro qq13 qq38 17 qq11 37 rfl rfl) qq6 _
       (@Tropic.spot_intro qq13 qq38 14 qq6 37 rfl rfl) (@Tropic.Op.subRow qq13 qq6 qq11))) _ qq51
     have qq53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 23 _ 37 rfl rfl) qq27 _ (@Tropic.spot_intro qq13 qq38 24 qq27 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 16 _ 37 rfl rfl)
       (@Tropic.Op.subRow qq13 _ qq27)) _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 25 _ 37 rfl rfl) qq20 _ (@Tropic.spot_intro qq13 qq38 26 qq20 37 rfl rfl) qq8 _
       (Tropic.spot_intro qq13 qq38 19 qq8 37 rfl rfl) (@Tropic.Op.subRow qq13 qq8 qq20)))
     have qq54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 11 qq21 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq20 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 18 qq10 37 rfl rfl) (Tropic.Op.subRow qq13 qq10 qq20)
     have qq55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq29 _ (@Tropic.spot_intro qq13 qq38 28 qq29 37 rfl rfl) qq27 _ (@Tropic.spot_intro qq13 qq38 24 qq27 37 rfl rfl) qq5 _
       (@Tropic.spot_intro qq13 qq38 15 qq5 37 rfl rfl) (@Tropic.Op.subRow qq13 qq5 qq27))) _ qq54
     have qq56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq13 qq38 qq28 _ (@Tropic.spot_intro qq13 qq38 27 qq28 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 25 _ 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 23 _ 37 rfl rfl)
       (@Tropic.Op.subRow qq13 _ _)) _ qq55
     have qq57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq50 _ qq52) _ (Tropic.Lin.rzPlus _ _ _ qq53 _ qq56)
     have qq58 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) qq24)
     have qq59 := Tropic.Lin.ofGood _ _ _ qq25 _ _ _ (Tropic.spot_intro qq13 qq38 22 qq24 37 rfl rfl) qq58
     let qq62 := Tropic.Step.two qq13
     have qq63 := Tropic.Lin.ofZero _ _ false qq23 _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq25 _ (Tropic.spot_intro qq13 qq38 13 qq25 37 rfl rfl) qq24 _ (Tropic.spot_intro qq13 qq38 22 qq24 37 rfl rfl) qq23 _
       (Tropic.spot_intro qq13 qq38 12 qq23 37 rfl rfl) (@Tropic.Op.subRow qq13 qq23 qq24)))
     have qq64 := Tropic.Lin.ofGood _ _ false qq23 false _ _ (Tropic.spot_intro qq13 qq38 22 qq24 37 rfl rfl) rfl
     have qq71 := fun (qq69 : Tropic.Good qq13 false false δ⁻¹) => @Iff.mp (0 < δ) (¬Tropic.Good qq13 true true δ) (Tropic.Op.ltNot qq13 qq24 δ) d0 (@Iff.mp _ _ (@Tropic.Step.inv_good qq13 δ _ rfl _ _) (@Tropic.Step.of_zero qq13 _ _ qq69))
     have qq72 := Tropic.Step.cmp_link qq13 (Scale.v g) (δ⁻¹) qq18 dm qq71
     have qq82 := @Iff.mp (Scale.R.val (f a x - qq26) ≤ Scale.R.val (f a qq7 - qq19)) (Tropic.Good qq13 true true qq28) (@Tropic.Op.leSub qq13 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) hz)
     have qq83 := Tropic.Lin.ofGood _ _ _ qq25 _ _ _ (Tropic.spot_intro qq13 qq38 27 qq28 37 rfl rfl) qq82
     have qq86 := Tropic.spot_intro qq13 qq38 35 (4 * ε) 37 rfl rfl
     have qq87 := Tropic.Op.scaleMul qq13 4 ε (4 * ε) 1 4 rfl (Tropic.Op.castRow qq13 4)
     have qq88 := Tropic.Lin.rscale _ _ _ _ qq86 _ _ (Tropic.spot_intro qq13 qq38 5 ε 37 rfl rfl) _ _ qq87
     have qq89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 _ _ qq86 qq32 _ (Tropic.spot_intro qq13 qq38 33 qq32 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 36 _ 37 rfl rfl) rfl)) _
       (@Tropic.Lin.radd qq13 qq38 qq35 _ (@Tropic.spot_intro qq13 qq38 37 qq35 37 rfl rfl) qq33 _ (@Tropic.spot_intro qq13 qq38 34 qq33 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 36 _ 37 rfl rfl) (@Tropic.Op.subRow qq13 _ qq33))
     have qq90 := Tropic.Lin.ofZero _ _ true qq32 _ (Tropic.Lin.rzPlus _ _ _ qq88 _ qq89)
     have qq93 := fun (qq91 : ¬Tropic.Good qq13 true false ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good qq13 true true ε) (Tropic.Op.ltNot qq13 qq24 ε) p (@Iff.mp _ _ (@Tropic.Step.inv_good qq13 ε _ rfl _ _) (@Tropic.Step.sign_cover qq13 _ qq91))
     have qq94 := Iff.mp (Tropic.Step.inv_good qq13 ε (ε⁻¹) rfl true false) (Classical.byContradiction qq93)
     have qq95 := Tropic.Lin.ofGood _ _ _ qq32 _ _ _ (Tropic.spot_intro qq13 qq38 5 ε 37 rfl rfl) qq94
     have qq96 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 5)) qq95 4
     have qq99 := Tropic.Op.scaleMul qq13 2 ε qq3 1 2 rfl (Tropic.Op.castRow qq13 2)
     have qq100 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq13 qq38 4 qq3 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 5 ε 37 rfl rfl) _ _ qq99
     have qq103 := @Iff.mp (0 < ε) (¬Tropic.Good qq13 true true ε) (Tropic.Op.ltNot qq13 qq24 ε) p
     have qq105 := fun (qq98 : Tropic.Good qq13 false false qq3) => have qq101 := (Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro qq13 qq38 4 qq3 37 rfl rfl) (Tropic.Step.of_zero qq13 qq3 true qq98) :);
       have qq102 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ qq100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) qq101 :);
       (Tropic.Lin.finish qq13 qq38 true ε true (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.spot_intro qq13 qq38 5 ε 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 4)) 1) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 5)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) qq102 1 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq103 :)
     have qq107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq4 _ (Tropic.spot_intro qq13 qq38 29 qq4 37 rfl rfl) a _ (Tropic.spot_intro qq13 qq38 1 a 37 rfl rfl) x _
       (@Tropic.spot_intro qq13 qq38 30 x 37 rfl rfl) (@Tropic.Op.subRow qq13 x a))) _ (@Tropic.Lin.rzPlus qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq15 _ (Tropic.spot_intro qq13 qq38 6 qq15 37 rfl rfl) a _
       (Tropic.spot_intro qq13 qq38 1 a 37 rfl rfl) b _ (@Tropic.spot_intro qq13 qq38 7 b 37 rfl rfl) (@Tropic.Op.subRow qq13 b a)) _ (@Tropic.Lin.radd qq13 qq38 qq31 _ (@Tropic.spot_intro qq13 qq38 32 qq31 37 rfl rfl) b _
       (@Tropic.spot_intro qq13 qq38 7 b 37 rfl rfl) x _ (@Tropic.spot_intro qq13 qq38 30 x 37 rfl rfl) (@Tropic.Op.subRow qq13 x b)))
     have qq109 := @Iff.mp _ (Tropic.Good qq13 true true qq31) (Tropic.Op.leSub qq13 x b) xb
     have qq110 := Tropic.Lin.ofGood _ _ _ qq4 _ _ _ (Tropic.spot_intro qq13 qq38 32 qq31 37 rfl rfl) qq109
     have qq115 := Tropic.Lin.ofZero _ _ true qq4 _ (@Tropic.Lin.rzPlus qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq4 _ (Tropic.spot_intro qq13 qq38 29 qq4 37 rfl rfl) a _ (Tropic.spot_intro qq13 qq38 1 a 37 rfl rfl) x _
       (@Tropic.spot_intro qq13 qq38 30 x 37 rfl rfl) (@Tropic.Op.subRow qq13 x a)) _ (@Tropic.Lin.radd qq13 qq38 qq30 _ (@Tropic.spot_intro qq13 qq38 31 qq30 37 rfl rfl) x _ (@Tropic.spot_intro qq13 qq38 30 x 37 rfl rfl) a _
       (Tropic.spot_intro qq13 qq38 1 a 37 rfl rfl) (@Tropic.Op.subRow qq13 a x)))
     have qq116 := @Iff.mp _ (Tropic.Good qq13 true true qq30) (Tropic.Op.leSub qq13 a x) ax
     have qq117 := Tropic.Lin.ofGood _ _ _ qq4 _ _ _ (Tropic.spot_intro qq13 qq38 31 qq30 37 rfl rfl) qq116
     have qq118 := Tropic.Lin.plus _ _ _ _ _ qq115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31))) qq117
     have qq120 := fun (qq114 : ¬Tropic.Good qq13 true false qq4) => Tropic.Lin.finish qq13 qq38 true qq4 false (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.spot_intro qq13 qq38 29 qq4 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 30)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 31))
       (Tropic.Pack.spot (Nat.pow 37 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31)))) qq118 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq114
     have qq136 := fun (qq134 : Tropic.Good qq13 false false qq33) => @Iff.mp (0 < qq33) (¬Tropic.Good qq13 true true qq33) (Tropic.Op.ltNot qq13 qq24 qq33) pos (Tropic.Step.of_zero qq13 qq33 true qq134)
     have qq137 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 34 qq33 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) (@Scale.R.mod G (f a b)) qq136 (Tropic.Mag.rootMark qq13 (Scale.v G))
     have qq142 := @Iff.mp _ (Tropic.Good qq13 true true qq35) (@Tropic.Op.leSub qq13 _ qq33) eq
     have qq143 := Tropic.Lin.ofGood _ _ _ qq32 _ _ _ (Tropic.spot_intro qq13 qq38 37 qq35 37 rfl rfl) qq142
     have qq150 := Tropic.checked qq13 qq38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 5)) 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) 2))) 37 rfl rfl
     have qq152 := fun (qq147 : ¬Tropic.Good qq13 true false qq3) => have qq148 := (Tropic.Lin.ofGood _ _ true ε true _ _ (Tropic.spot_intro qq13 qq38 4 qq3 37 rfl rfl) (Tropic.Step.sign_cover _ _ qq147) :);
       have qq149 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ qq100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) qq148 :);
       (Tropic.Lin.finish qq13 qq38 true ε true (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.spot_intro qq13 qq38 5 ε 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 4)) 1) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 5)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) qq149 1 qq150 qq103 :)
     have qq160 := fun (qq85 : ¬Tropic.Cmp qq13 (Scale.v G) qq5 qq18) => have qq123 := (fun (qq113 : Tropic.Good qq13 true true qq4) => have qq121 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction qq120) qq113 :);
       have qq122 := (Tropic.Step.prod_right qq13 qq3 qq4 qq5 rfl qq121 :); (Tropic.Step.cmp_z _ _ _ _ qq85 qq122 :) :); have qq125 := (fun (qq106 : ¬Tropic.Promo qq13 true qq4 qq15) => have qq108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro qq13 qq38 6 qq15 37 rfl rfl) qq106 :); have qq111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) qq108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 32))) qq110 :);
       have qq112 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq4 _ qq107) _ qq111 :); (Tropic.Lin.finish qq13 qq38 true qq4 true (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.spot_intro qq13 qq38 29 qq4 37 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 30))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 32))
       (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 30)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 32))))) qq112 0
       (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq123 :) :); have qq126 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq125) :); have qq129 := (fun (qq127 : Tropic.Good qq13 false false qq4) =>
       have qq128 := (Tropic.Step.prod_right qq13 qq3 qq4 qq5 rfl qq127 :); (Tropic.Step.cmp_z _ _ _ _ qq85 qq128 :) :); have qq130 := (Tropic.Step.prod_nz qq13 qq3 qq15 qq32 rfl qq105 (Tropic.Step.cmp_link _ qq62 _ _ qq126 qq129) :);
       have qq131 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 4 qq3 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 6 qq15 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 33 qq32 37 rfl rfl) rfl qq130 :);
       have qq132 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq131) :); have qq133 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq13 qq38 _ _ (@Tropic.Mag.ofMul qq13 qq38 qq3 _
       (@Tropic.spot_intro qq13 qq38 4 qq3 37 rfl rfl) qq4 _ (@Tropic.spot_intro qq13 qq38 29 qq4 37 rfl rfl) qq5 _ (Tropic.spot_intro qq13 qq38 15 qq5 37 rfl rfl) rfl (@Tropic.Step.cmp_z qq13 _ qq5 qq18 qq85))) _ qq132 :);
       have qq140 := (fun (qq97 : Tropic.Cmp qq13 qq62 qq32 qq33) => have qq138 := (Tropic.Mag.plus _ _ _ _ qq137 _ (@Tropic.Mag.plus qq13 qq38 _ _ (@Tropic.Mag.weak qq13 qq38 _ qq62 qq4 _
       (Tropic.spot_intro qq13 qq38 29 qq4 37 rfl rfl) qq15 _ (Tropic.spot_intro qq13 qq38 6 qq15 37 rfl rfl) qq126 qq129 (@Tropic.Mag.twoMark qq13 _)) _ (@Tropic.Mag.weak qq13 qq38 _ qq62 qq32 _
       (Tropic.spot_intro qq13 qq38 33 qq32 37 rfl rfl) qq33 _ (Tropic.spot_intro qq13 qq38 34 qq33 37 rfl rfl) qq97 qq130 (@Tropic.Mag.twoMark qq13 _))) :); have qq139 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 15 qq5 37 rfl rfl) qq85 qq72 _ (Tropic.Mag.plus _ _ _ _ qq133 _ qq138) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq139 :) :);
       have qq141 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 34 qq33 37 rfl rfl) qq140 :); have qq144 := (Tropic.Lin.plus qq13 qq38 true qq32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 34))) qq141
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 37))) qq143 :); have qq145 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq90 _ qq96) _ qq144 :); have qq155 := (fun (qq153 : ¬Tropic.Good qq13 true false qq15) =>
       Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq125) (Tropic.Step.sign_cover _ _ qq153) :); have qq156 := (Tropic.Step.prod_sign qq13 qq3 qq15 qq32 rfl false false (Classical.byContradiction qq152)
       (Classical.byContradiction qq155) :); have qq158 := (fun (qq146 : Tropic.Good qq13 true true qq32) => Tropic.Step.prod_nz qq13 qq3 qq15 qq32 rfl qq105 (Tropic.Step.cmp_link _ qq62 _ _ qq126 qq129)
       (Tropic.Step.sign_zero _ _ qq156 qq146) :); (Tropic.Lin.finish qq13 qq38 true qq32 true (Tropic.Pack.spot (Nat.pow 37 33)) (Tropic.spot_intro qq13 qq38 33 qq32 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 35)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 5)) 4))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 35)) (Tropic.Pack.spot (Nat.pow 37 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 36))))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 37)) (Tropic.Pack.spot (Nat.pow 37 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 36)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                                      (Nat.pow 37 5)) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 37))))) qq145 0
                                                      (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq158 :)
     have qq161 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq5) (Classical.byContradiction qq160)
     have qq162 := @Iff.mp _ (¬Tropic.Cmp qq13 (Scale.v G) qq18 qq29) (@Iff.refl _) qq161
     have qq165 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl)
     have qq166 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq165)
     have qq167 := Tropic.spot_intro qq13 qq38 38 (Scale.v g) 37 rfl rfl
     have qq171 := fun (qq169 : Tropic.Good qq13 false false qq17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq169)
     have qq180 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq13 qq38 39 2 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) _ _ (Tropic.Op.castRow qq13 2)
     have qq181 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 42 qq37 37 rfl rfl) _ _ qq167 _ _ (Tropic.spot_intro qq13 qq38 39 2 37 rfl rfl) (Tropic.Op.subRow qq13 2 (Scale.v g))
     have qq182 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq36 _ (@Tropic.spot_intro qq13 qq38 40 qq36 37 rfl rfl) qq18 _ (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) δ _
       (Tropic.spot_intro qq13 qq38 41 δ 37 rfl rfl) (@Tropic.Op.subRow qq13 δ qq18)) 2) _ qq181
     have qq183 := Tropic.Lin.ofZero _ _ true δ _ (Tropic.Lin.rzPlus _ _ _ qq180 _ qq182)
     have qq185 := @Iff.mp (δ ≤ 1) (Tropic.Good qq13 true true qq36) (Tropic.Op.leSub qq13 δ qq18) d1
     have qq186 := Tropic.Lin.ofGood _ _ _ δ _ _ _ (Tropic.spot_intro qq13 qq38 40 qq36 37 rfl rfl) qq185
     have qq187 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 40))) qq186 2
     have qq188 := @Iff.mp _ (Tropic.Good qq13 true true qq37) (Tropic.Op.leSub qq13 2 (Scale.v g)) (Scale.two_le g)
     have qq189 := Tropic.Lin.ofGood _ _ _ δ _ _ _ (Tropic.spot_intro qq13 qq38 42 qq37 37 rfl rfl) qq188
     have qq190 := Tropic.Lin.plus _ _ _ _ _ qq187 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 42))) qq189
     have qq191 := @Iff.mp (0 < δ) (¬Tropic.Good qq13 true true δ) (Tropic.Op.ltNot qq13 qq24 δ) d0
     have qq193 := fun (qq179 : ¬Tropic.Promo qq13 true δ (Scale.v g)) => have qq184 := (Tropic.Lin.plus _ _ _ _ _ qq183 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 38))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq167 qq179) :);
       (Tropic.Lin.finish qq13 qq38 true δ true (Tropic.Pack.spot (Nat.pow 37 41)) (Tropic.spot_intro qq13 qq38 41 δ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 37 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 10)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 40)) (Tropic.Pack.spot
          (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 41)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 42)) (Tropic.Pack.spot (Nat.pow 37 38))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 37 39)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 38)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 40))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 42)))))
          (Tropic.Lin.plus _ _ _ _ _ qq184 _ qq190) 1 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq191 :)
     have qq194 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq193)
     have qq196 := Tropic.Step.inv_good qq13 δ (δ⁻¹) rfl false false
     have qq200 := fun (qq195 : Tropic.Good qq13 false false δ) => have qq197 := (Tropic.Step.of_zero qq13 (δ⁻¹) true (Iff.mpr qq196 qq195) :); have qq198 := (Iff.mp (Tropic.Step.inv_good qq13 δ (δ⁻¹) rfl true true) qq197 :);
       (@Iff.mp (0 < δ) (¬Tropic.Good qq13 true true δ) (Tropic.Op.ltNot qq13 qq24 δ) d0 qq198 :)
     have qq201 := Tropic.Mag.weak _ _ _ _ _ _ qq167 _ _ (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) hG (Tropic.Step.cmp_link _ qq62 _ _ qq194 qq200) (Tropic.Mag.rootMark qq13 (Scale.v G))
     have qq235 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq39) _ (@Tropic.Lin.rzPlus qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq15 _ (Tropic.spot_intro qq13 qq38 6 qq15 37 rfl rfl) a _
       (Tropic.spot_intro qq13 qq38 1 a 37 rfl rfl) b _ (@Tropic.spot_intro qq13 qq38 7 b 37 rfl rfl) (@Tropic.Op.subRow qq13 b a)) _ (@Tropic.Lin.radd qq13 qq38 qq16 _ (@Tropic.spot_intro qq13 qq38 8 qq16 37 rfl rfl) b _
       (@Tropic.spot_intro qq13 qq38 7 b 37 rfl rfl) qq7 _ (Tropic.spot_intro qq13 qq38 2 qq7 37 rfl rfl) (@Tropic.Op.subRow qq13 qq7 b)))
     have qq249 := fun (qq247 : ¬Tropic.Good qq13 true false qq15) => Tropic.Lin.finish qq13 qq38 true qq15 false (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.spot_intro qq13 qq38 6 qq15 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 32)) (Tropic.Pack.spot (Nat.pow 37 7)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 30)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 32))))) (@Tropic.Lin.plus qq13 qq38 _ qq15 _
       (@Tropic.Lin.ofZero qq13 qq38 _ qq15 _ qq107) _ (@Tropic.Lin.plus qq13 qq38 _ qq15 _ (@Tropic.Lin.ofGood qq13 qq38 _ qq15 _ qq4 _ (Tropic.spot_intro qq13 qq38 29 qq4 37 rfl rfl) (Classical.byContradiction qq120)) _
       (@Tropic.Lin.ofGood qq13 qq38 _ qq15 _ qq31 _ (Tropic.spot_intro qq13 qq38 32 qq31 37 rfl rfl) qq109))) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq247
     have qq250 := Tropic.Step.prod_sign qq13 qq3 qq15 qq32 rfl false false (Classical.byContradiction qq152) (Classical.byContradiction qq249)
     have qq256 := Tropic.checked qq13 qq38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 35)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 37 5)) 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 35)) (Tropic.Pack.spot (Nat.pow 37 33))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 37)) (Tropic.Pack.spot (Nat.pow 37 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 36)))))) (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 37 5)) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 37))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 33))) 1))) 37 rfl rfl
     have qq265 := @Iff.mp _ (Tropic.Good qq13 true true qq16) (Tropic.Op.leSub qq13 qq7 b) yb
     have qq266 := Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq13 qq38 8 qq16 37 rfl rfl) qq265
     have qq274 := Tropic.checked qq13 qq38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 1))) 37 rfl rfl
     have qq276 := fun (qq1 : ¬AlmostLE (Scale.v g) qq6 qq11) => have qq68 := (fun (qq67 : ¬Tropic.Cmp qq13 (Scale.v g) qq18 qq23) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq67) :); have qq73 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq68) qq72 :); have qq75 := (fun (qq61 : ¬Tropic.Cmp qq13 qq62 qq23 qq25) => have qq65 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq13 qq38 13 qq25 37 rfl rfl) qq61 :);
       have qq66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 22)) qq64 (Tropic.Pack.spot (Nat.pow 37 13)) qq65 :); (Tropic.Lin.finish qq13 qq38 false qq23 false (Tropic.Pack.spot (Nat.pow 37 12))
       (Tropic.spot_intro qq13 qq38 12 qq23 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 22))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 22)) (Tropic.Pack.spot (Nat.pow 37 13)))) (Tropic.Lin.plus _ _ _ _ _ qq63 _ qq66) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq73 :) :); have qq77 := (fun
       (qq60 : ¬Tropic.Good qq13 false false (Tropic.Op.sub qq13 qq23 qq22)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq75) qq73 (Tropic.Op.maxComp qq13 qq22 qq24 qq60) :); have qq78 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction qq77) :); have qq79 := (Tropic.Lin.ofGood _ _ _ qq25 _ _ _ (@Tropic.spot_intro qq13 qq38 21 _ 37 rfl rfl) qq78 :); have qq80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 22)) qq59
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 21))) qq79 :); have qq81 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq25 _ qq57) _ qq80 :); have qq163 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq75) qq73 :); have qq207 := (fun (qq84 : Tropic.Promo qq13 false qq25 qq29) => have qq164 := (Tropic.Step.cmp_link _ qq62 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq84) qq163 :); have qq177 := (fun
       (qq168 : Tropic.Cmp qq13 qq62 qq17 qq18) => have qq172 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 9 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) qq168 qq171 (Tropic.Mag.twoMark qq13
       (Scale.v G)) :); have qq173 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq13 qq38 9 qq17 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq166 _ qq172) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
       have qq174 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 12 qq23 37 rfl rfl) (Classical.byContradiction qq68) qq72 qq173 :);
       have qq175 := (Tropic.Mag.plus _ _ _ _ qq174 _ (@Tropic.Mag.plus qq13 qq38 _ _ (@Tropic.Mag.weak qq13 qq38 _ qq62 qq23 _ (Tropic.spot_intro qq13 qq38 12 qq23 37 rfl rfl) qq25 _ (Tropic.spot_intro qq13 qq38 13 qq25 37 rfl rfl)
       (Classical.byContradiction qq75) qq73 (Tropic.Mag.twoMark qq13 (Scale.v G))) _ (@Tropic.Mag.weak qq13 qq38 _ qq62 qq25 _ (Tropic.spot_intro qq13 qq38 13 qq25 37 rfl rfl) qq29 _ (Tropic.spot_intro qq13 qq38 28 qq29 37 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ qq84) qq163 (Tropic.Mag.twoMark qq13 (Scale.v G)))) :); have qq176 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq29 37 rfl rfl) _ _
       (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) qq162 qq164 _ qq175 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq176 :) :); have qq178 := (Tropic.Mag.weak _ _ _ qq62 _ _
       (Tropic.spot_intro qq13 qq38 9 qq17 37 rfl rfl) _ _ qq167 (Tropic.Step.cost_ub _ _ qq177) qq171 (Tropic.Mag.twoMark qq13 (Scale.v G)) :); have qq202 := (Tropic.Mag.plus _ _ _ _ qq166 _ (Tropic.Mag.plus _ _ _ _ qq178 _ qq201) :);
       have qq203 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq13 qq38 9 qq17 37 rfl rfl) _ qq202 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); have qq204 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 12 qq23 37 rfl rfl) (Classical.byContradiction qq68) qq72 qq203 :); have qq205 := (Tropic.Mag.plus _ _ _ _ qq204 _ (@Tropic.Mag.plus qq13 qq38 _ _
       (@Tropic.Mag.weak qq13 qq38 _ qq62 qq23 _ (Tropic.spot_intro qq13 qq38 12 qq23 37 rfl rfl) qq25 _ (Tropic.spot_intro qq13 qq38 13 qq25 37 rfl rfl) (Classical.byContradiction qq75) qq73 (Tropic.Mag.twoMark qq13 (Scale.v G))) _
       (@Tropic.Mag.weak qq13 qq38 _ qq62 qq25 _ (Tropic.spot_intro qq13 qq38 13 qq25 37 rfl rfl) qq29 _ (Tropic.spot_intro qq13 qq38 28 qq29 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq84) qq163 (Tropic.Mag.twoMark qq13 (Scale.v G)))) :);
       have qq206 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq29 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) qq162 qq164 _ qq205 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq206 :) :); have qq208 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq29 37 rfl rfl) qq207 :); have qq215 := (fun (qq212 : Tropic.Good qq13 true true qq25) =>
       have qq213 := (Tropic.Step.sign_zero _ qq25 (Tropic.Op.maxY qq13 qq22 qq24) qq212 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq75) qq73 qq213 :) :); have qq217 := (fun (qq48 : ¬Tropic.Promo qq13 true qq25 qq21) =>
       have qq209 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 11 qq21 37 rfl rfl) qq48 :); have qq210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 28)) qq208 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 11))) qq209 :); have qq211 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27))) qq83 _ qq210 :); (Tropic.Lin.finish qq13 qq38 true qq25 true (Tropic.Pack.spot (Nat.pow 37 13))
       (Tropic.spot_intro qq13 qq38 13 qq25 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14))
       (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25))
       (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 27)) (Tropic.Pack.spot (Nat.pow 37 25)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 28)) (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 37 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 28)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 11)))))) (Tropic.Lin.plus _ _ _ _ _ qq81 _ qq211) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq215 :) :); have qq218 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq217) :); have qq230 := (fun
       (qq47 : ¬Tropic.Cmp qq13 (Scale.v G) qq18 qq21) => have qq223 := (fun (qq219 : Tropic.Cmp qq13 qq62 qq17 qq18) => have qq220 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) _ _
       (Tropic.spot_intro qq13 qq38 12 qq23 37 rfl rfl) (Classical.byContradiction qq68) qq72 (@Tropic.Mag.forceMark qq13 qq38 _ _ _ (Tropic.spot_intro qq13 qq38 9 qq17 37 rfl rfl) _ (@Tropic.Mag.plus qq13 qq38 _ _ qq166 _
       (@Tropic.Mag.weak qq13 qq38 _ qq62 qq17 _ (Tropic.spot_intro qq13 qq38 9 qq17 37 rfl rfl) qq18 _ (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) qq219 qq171 (Tropic.Mag.twoMark qq13 (Scale.v G))))
       (@Tropic.checked qq13 qq38 _ 37 rfl rfl)) :); have qq221 := (Tropic.Mag.plus _ _ _ _ qq220 _ (@Tropic.Mag.plus qq13 qq38 _ _ (@Tropic.Mag.weak qq13 qq38 _ qq62 qq23 _ (Tropic.spot_intro qq13 qq38 12 qq23 37 rfl rfl) qq25 _
       (Tropic.spot_intro qq13 qq38 13 qq25 37 rfl rfl) (Classical.byContradiction qq75) qq73 (Tropic.Mag.twoMark qq13 (Scale.v G))) _ (@Tropic.Mag.weak qq13 qq38 _ qq62 qq25 _ (Tropic.spot_intro qq13 qq38 13 qq25 37 rfl rfl) qq21 _
       (Tropic.spot_intro qq13 qq38 11 qq21 37 rfl rfl) qq218 qq163 (Tropic.Mag.twoMark qq13 (Scale.v G)))) :); have qq222 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 11 qq21 37 rfl rfl) _ _
       (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) qq47 (Tropic.Step.cmp_link _ qq62 _ _ qq218 qq163) _ qq221 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq222 :) :);
       have qq224 := (Tropic.Mag.weak _ _ _ qq62 _ _ (Tropic.spot_intro qq13 qq38 9 qq17 37 rfl rfl) _ _ qq167 (Tropic.Step.cost_ub _ _ qq223) qq171 (Tropic.Mag.twoMark qq13 (Scale.v G)) :); have qq225 := (Tropic.Mag.plus _ _ _ _ qq166 _
       (Tropic.Mag.plus _ _ _ _ qq224 _ qq201) :); have qq226 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq13 qq38 9 qq17 37 rfl rfl) _ qq225 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); have qq227 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 12 qq23 37 rfl rfl) (Classical.byContradiction qq68) qq72 qq226 :); have qq228 := (Tropic.Mag.plus _ _ _ _ qq227 _ (@Tropic.Mag.plus qq13 qq38 _ _
       (@Tropic.Mag.weak qq13 qq38 _ qq62 qq23 _ (Tropic.spot_intro qq13 qq38 12 qq23 37 rfl rfl) qq25 _ (Tropic.spot_intro qq13 qq38 13 qq25 37 rfl rfl) (Classical.byContradiction qq75) qq73 (Tropic.Mag.twoMark qq13 (Scale.v G))) _
       (@Tropic.Mag.weak qq13 qq38 _ qq62 qq25 _ (Tropic.spot_intro qq13 qq38 13 qq25 37 rfl rfl) qq21 _ (Tropic.spot_intro qq13 qq38 11 qq21 37 rfl rfl) qq218 qq163 (Tropic.Mag.twoMark qq13 (Scale.v G)))) :);
       have qq229 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 11 qq21 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) qq47 (Tropic.Step.cmp_link _ qq62 _ _ qq218 qq163) _ qq228
       (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq229 :) :); have qq232 := (fun (qq46 : Tropic.Cmp qq13 (Scale.v G) qq10 qq18) => @Iff.mp _ (¬Tropic.Cmp qq13 (Scale.v G) qq18 qq21) (@Iff.refl _)
       (@Tropic.Op.impApp _ _ (@Scale.res_approx G qq10) qq46) (Classical.byContradiction qq230) :); have qq239 := (fun (qq237 : Tropic.Good qq13 false false qq9) => have qq238 := (Tropic.Step.prod_right qq13 qq3 qq9 qq10 rfl qq237 :);
       (Tropic.Step.cmp_z _ _ _ _ qq232 qq238 :) :); have qq263 := (fun (qq236 : Tropic.Promo qq13 true qq9 qq15) => have qq240 := (Tropic.Step.cmp_link _ qq62 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq236) qq239 :);
       have qq241 := (Tropic.Step.prod_nz qq13 qq3 qq15 qq32 rfl qq105 qq240 :); have qq242 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 4 qq3 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 6 qq15 37 rfl rfl) _ _
       (Tropic.spot_intro qq13 qq38 33 qq32 37 rfl rfl) rfl qq241 :); have qq243 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq242) :); have qq244 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq13 qq38 _ _
       (@Tropic.Mag.ofMul qq13 qq38 qq3 _ (Tropic.spot_intro qq13 qq38 4 qq3 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 0 qq9 37 rfl rfl) qq10 _ (Tropic.spot_intro qq13 qq38 18 qq10 37 rfl rfl) rfl
       (@Tropic.Step.cmp_z qq13 _ qq10 qq18 qq232))) _ qq243 :); have qq252 := (fun (qq246 : Tropic.Good qq13 true true qq32) => Tropic.Step.prod_nz qq13 qq3 qq15 qq32 rfl qq105 qq240 (Tropic.Step.sign_zero _ _ qq250 qq246) :);
       have qq258 := (fun (qq245 : ¬Tropic.Cmp qq13 qq62 qq32 qq33) => have qq253 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 34 qq33 37 rfl rfl) qq245 :); have qq254 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 34))) qq253 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 37))) qq143 :); have qq255 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq90 _ qq96) _ qq254 :);
       (Tropic.Lin.finish qq13 qq38 true qq32 true (Tropic.Pack.spot (Nat.pow 37 33)) (Tropic.spot_intro qq13 qq38 33 qq32 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 37 35)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 5)) 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 35))
       (Tropic.Pack.spot (Nat.pow 37 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 37)) (Tropic.Pack.spot (Nat.pow 37 34))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 36)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 5)) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 34))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 37))))) qq255 0 qq256 qq252 :) :); have qq259 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 33 qq32 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 34 qq33 37 rfl rfl) (Classical.byContradiction qq258) qq241
       (Tropic.Mag.twoMark qq13 (Scale.v G)) :); have qq260 := (Tropic.Mag.weak _ _ _ qq62 _ _ (Tropic.spot_intro qq13 qq38 0 qq9 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 6 qq15 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq236) qq239
       (Tropic.Mag.twoMark qq13 (Scale.v G)) :); have qq261 := (Tropic.Mag.plus _ _ _ _ qq137 _ (Tropic.Mag.plus _ _ _ _ qq259 _ qq260) :); have qq262 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 10 qq18 37 rfl rfl) _ _
       (Tropic.spot_intro qq13 qq38 18 qq10 37 rfl rfl) qq232 qq72 _ (Tropic.Mag.plus _ _ _ _ qq244 _ qq261) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq262 :) :); have qq264 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro qq13 qq38 6 qq15 37 rfl rfl) qq263 :); have qq267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) qq264 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) qq266 :);
       have qq268 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq9 _ qq235) _ qq267 :); have qq270 := (fun (qq234 : ¬Tropic.Good qq13 true true qq9) => Tropic.Lin.finish qq13 qq38 true qq9 true (Tropic.Pack.spot (Nat.pow 37 0))
       (Tropic.spot_intro qq13 qq38 0 qq9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 8))))) qq268 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq234 :); have qq271 := (Tropic.Step.prod_sign qq13 qq3 qq9 qq10 rfl false true (Classical.byContradiction qq152)
       (Classical.byContradiction qq270) :); have qq273 := (fun (qq45 : Tropic.Good qq13 true false qq9) => have qq233 := (Tropic.Step.prod_sign qq13 qq3 qq9 qq10 rfl false false (Classical.byContradiction qq152) qq45 :);
       (Tropic.Step.cmp_z _ _ _ _ qq232 (Tropic.Step.sign_zero _ _ qq233 qq271) :) :); (Tropic.Lin.finish qq13 qq38 true qq9 false (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.spot_intro qq13 qq38 0 qq9 37 rfl rfl) (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap
                                                                                          (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 2)))
                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))) qq44 0 qq274 qq273 :)
     exact Classical.byContradiction qq276)

  change a ≤ y at ya; change y ≤ b at yb
  by_cases near : y-a ≤ δ
  · have ed : ε * δ ≤ ε := by (set_option backward.isDefEq.respectTransparency false in
                               have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                               have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               have qq7 := fun (qq1 : ¬ε * δ ≤ ε) => have qq4 : (0 : (Obj.El (fixed ℝ))) < (min 1 (Scale.R.val (f a b) / (4 + 2 * (b - a)))) := (p :);
                                 have qq5 : ((min 1 (Scale.R.val (f a b) / (4 + 2 * (b - a)))) : (Obj.El (fixed ℝ))) < (ε * δ) := ((not_le.mp qq1) :);
                                 (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr qq4)) (sub_nonneg.mpr d1)) + qq5 : (0 : (Obj.El (fixed ℝ))) < 0) :)
                               exact Classical.byContradiction qq7)
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := hsmall _ _ (@le_rfl (Obj.El (fixed ℝ)) instPreorderHy a) ya yb near
     have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
     let qq5 := Tropic.Step.one qq4
     let qq6 := ε * δ
     let qq7 := Scale.R.val (f a y) - qq6
     let qq8 := max qq7 0
     have qq9 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v g) qq5 qq8) (@Iff.refl _) qq2
     have qq11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq12 := 2 * ε
     let qq13 := qq12 * (b - a)
     let qq14 := Scale.R.val (f a b) - qq13
     let qq15 := y - a
     let qq16 := qq12 * qq15
     let qq17 := max (qq14 - (Scale.R.val (f a y) - qq16)) 0
     have qq18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let qq19 := Tropic.Op.sub qq4 (4 * ε + qq13) (Scale.R.val (f a b))
     let qq20 := Tropic.Op.sub qq4 qq6 ε
     let qq21 := Tropic.Op.sub qq4 a y
     let qq22 : (Tropic.Basis qq4) := { base := 55, env := Tropic.fork qq4 12 (Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq8) (Tropic.fork qq4 1 (fun h => qq5) fun h => ε)) (Tropic.fork qq4 3 (fun h => δ)
                                          (Tropic.fork qq4 4 (fun h => qq6) fun h => ε⁻¹))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => δ⁻¹) (Tropic.fork qq4 7 (fun h => qq14) fun h => qq13)) (Tropic.fork qq4 10 (Tropic.fork qq4 9
                                          (fun h => Scale.R.val (f a b)) fun h => Scale.R.val (f a y) - qq16) (Tropic.fork qq4 11 (fun h => qq16) fun h => Scale.R.val (f a y))))) (Tropic.fork qq4 19 (Tropic.fork qq4 15 (Tropic.fork qq4 13
       (fun h => qq14 - (Scale.R.val (f a y) - qq16)) (Tropic.fork qq4 14 (fun h => Tropic.Op.sub qq4 qq17 (qq14 - (Scale.R.val (f a y) - qq16))) fun h => qq17)) (Tropic.fork qq4 17 (Tropic.fork qq4 16 (fun h => qq7) fun h =>
       Tropic.Op.sub qq4 qq8 qq7) (Tropic.fork qq4 18 (fun h => 4 * ε) fun h => 4 * ε + qq13))) (Tropic.fork qq4 22 (Tropic.fork qq4 20 (fun h => qq19) (Tropic.fork qq4 21 (fun h => qq20) fun h => qq12)) (Tropic.fork qq4 24
       (Tropic.fork qq4 23 (fun h => qq15) fun h => a) (Tropic.fork qq4 25 (fun h => y) fun h => qq21)))) }
     have qq23 := Tropic.spot_intro qq4 qq22 9 (Scale.R.val (f a b)) 55 rfl rfl
     have qq24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq22 7 qq14 55 rfl rfl) _ _ (Tropic.spot_intro qq4 qq22 8 qq13 55 rfl rfl) _ _ qq23 (Tropic.Op.subRow qq4 (Scale.R.val (f a b)) qq13)
     have qq25 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq4 qq22 _ _ (@Tropic.spot_intro qq4 qq22 10 _ 55 rfl rfl) qq16 _ (@Tropic.spot_intro qq4 qq22 11 qq16 55 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq22 12 _ 55 rfl rfl)
       (@Tropic.Op.subRow qq4 _ qq16))
     have qq26 := Tropic.spot_intro qq4 qq22 12 (Scale.R.val (f a y)) 55 rfl rfl
     have qq27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq22 16 qq7 55 rfl rfl) _ _ (Tropic.spot_intro qq4 qq22 4 qq6 55 rfl rfl) _ _ qq26 (Tropic.Op.subRow qq4 (Scale.R.val (f a y)) qq6)
     have qq28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq22 _ (@Tropic.Lin.radd qq4 qq22 _ _ (@Tropic.spot_intro qq4 qq22 14 _ 55 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq22 13 _ 55 rfl rfl) qq17 _
       (@Tropic.spot_intro qq4 qq22 15 qq17 55 rfl rfl) (@Tropic.Op.subRow qq4 qq17 _))) _ qq27
     have qq29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 qq22 _ _ (@Tropic.spot_intro qq4 qq22 13 _ 55 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq22 10 _ 55 rfl rfl) qq14 _ (Tropic.spot_intro qq4 qq22 7 qq14 55 rfl rfl)
       (@Tropic.Op.subRow qq4 qq14 _)) _ qq28
     have qq30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq24 _ qq25) _ qq29
     have qq31 := Tropic.Op.scaleMul qq4 4 ε (4 * ε) 1 4 rfl (Tropic.Op.castRow qq4 4)
     have qq32 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq4 qq22 18 (4 * ε) 55 rfl rfl) _ _ (Tropic.spot_intro qq4 qq22 2 ε 55 rfl rfl) _ _ qq31
     have qq33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq22 _ (@Tropic.Lin.radd qq4 qq22 _ _ (@Tropic.spot_intro qq4 qq22 17 _ 55 rfl rfl) qq7 _ (Tropic.spot_intro qq4 qq22 16 qq7 55 rfl rfl) qq8 _
       (@Tropic.spot_intro qq4 qq22 0 qq8 55 rfl rfl) (@Tropic.Op.subRow qq4 qq8 qq7))) _ qq32
     have qq34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 qq22 qq19 _ (@Tropic.spot_intro qq4 qq22 20 qq19 55 rfl rfl) _ _ qq23 _ _ (@Tropic.spot_intro qq4 qq22 19 _ 55 rfl rfl) (@Tropic.Op.subRow qq4 _ _)) _
       (@Tropic.Lin.rzTimes qq4 qq22 _ (@Tropic.Lin.radd qq4 qq22 qq20 _ (@Tropic.spot_intro qq4 qq22 21 qq20 55 rfl rfl) ε _ (Tropic.spot_intro qq4 qq22 2 ε 55 rfl rfl) qq6 _ (Tropic.spot_intro qq4 qq22 4 qq6 55 rfl rfl)
       (@Tropic.Op.subRow qq4 qq6 ε)) 4)
     have qq35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq22 _ (@Tropic.Lin.radd qq4 qq22 _ _ (Tropic.spot_intro qq4 qq22 18 (4 * ε) 55 rfl rfl) qq13 _ (Tropic.spot_intro qq4 qq22 8 qq13 55 rfl rfl) _ _
       (@Tropic.spot_intro qq4 qq22 19 _ 55 rfl rfl) rfl)) _ qq34
     have qq36 := Tropic.Lin.rzPlus _ _ _ qq30 _ (Tropic.Lin.rzPlus _ _ _ qq33 _ qq35)
     have qq40 := Tropic.Op.scaleMul qq4 2 ε qq12 1 2 rfl (Tropic.Op.castRow qq4 2)
     have qq41 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq4 qq22 22 qq12 55 rfl rfl) _ _ (Tropic.spot_intro qq4 qq22 2 ε 55 rfl rfl) _ _ qq40
     have qq42 := Tropic.Lin.rzPlus _ _ _ qq41 _ (@Tropic.Lin.rzTimes qq4 qq22 _ (@Tropic.Lin.radd qq4 qq22 qq20 _ (@Tropic.spot_intro qq4 qq22 21 qq20 55 rfl rfl) ε _ (Tropic.spot_intro qq4 qq22 2 ε 55 rfl rfl) qq6 _
       (Tropic.spot_intro qq4 qq22 4 qq6 55 rfl rfl) (@Tropic.Op.subRow qq4 qq6 ε)) 2)
     have qq44 := @Iff.mp _ (Tropic.Good qq4 true true qq20) (Tropic.Op.leSub qq4 qq6 ε) ed
     have qq45 := Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro qq4 qq22 21 qq20 55 rfl rfl) qq44
     have qq46 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 21))) qq45 2
     let qq51 := Tropic.Step.zero qq4
     have qq55 := fun (qq50 : Tropic.Good qq4 false false ε) => have qq52 := (Iff.mpr (Tropic.Step.inv_good qq4 ε (ε⁻¹) rfl false false) qq50 :); have qq53 := (Iff.mp (Tropic.Step.inv_good qq4 ε (ε⁻¹) rfl true true) (Tropic.Step.of_zero qq4
       (ε⁻¹) true qq52) :); (@Iff.mp (0 < ε) (¬Tropic.Good qq4 true true ε) (Tropic.Op.ltNot qq4 qq51 ε) p qq53 :)
     have qq60 := fun (qq56 : Tropic.Good qq4 false false δ) => have qq57 := (Iff.mpr (Tropic.Step.inv_good qq4 δ (δ⁻¹) rfl false false) qq56 :); have qq58 := (Iff.mp (Tropic.Step.inv_good qq4 δ (δ⁻¹) rfl true true) (Tropic.Step.of_zero qq4
       (δ⁻¹) true qq57) :); (@Iff.mp (0 < δ) (¬Tropic.Good qq4 true true δ) (Tropic.Op.ltNot qq4 qq51 δ) d0 qq58 :)
     have qq63 := fun (qq61 : ¬Tropic.Good qq4 true false ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good qq4 true true ε) (Tropic.Op.ltNot qq4 qq51 ε) p (@Iff.mp _ _ (Tropic.Step.inv_good qq4 ε (ε⁻¹) rfl true true)
       (@Tropic.Step.sign_cover qq4 _ qq61))
     have qq64 := Iff.mp (Tropic.Step.inv_good qq4 ε (ε⁻¹) rfl true false) (Classical.byContradiction qq63)
     have qq67 := fun (qq65 : ¬Tropic.Good qq4 true false δ⁻¹) => @Iff.mp (0 < δ) (¬Tropic.Good qq4 true true δ) (Tropic.Op.ltNot qq4 qq51 δ) d0 (@Iff.mp _ _ (Tropic.Step.inv_good qq4 δ (δ⁻¹) rfl true true)
       (@Tropic.Step.sign_cover qq4 _ qq65))
     have qq68 := Iff.mp (Tropic.Step.inv_good qq4 δ (δ⁻¹) rfl true false) (Classical.byContradiction qq67)
     have qq69 := Tropic.Step.prod_sign qq4 ε δ qq6 rfl false false qq64 qq68
     have qq71 := fun (qq49 : Tropic.Good qq4 true true qq6) => Tropic.Step.prod_nz qq4 ε δ qq6 rfl qq55 qq60 (Tropic.Step.sign_zero _ _ qq69 qq49)
     have qq73 := fun (qq39 : ¬Tropic.Promo qq4 true qq6 qq12) => have qq43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq22 22 qq12 55 rfl rfl) qq39 :); have qq47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 55 22))) qq43 _ qq46 :); have qq48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq6 _ qq42) _ qq47 :);
       (Tropic.Lin.finish qq4 qq22 true qq6 true (Tropic.Pack.spot (Nat.pow 55 4)) (Tropic.spot_intro qq4 qq22 4 qq6 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 22)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 2)) 2))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 21)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 55 4)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 21))) 2))) qq48 1
          (@Tropic.checked qq4 qq22 _ 55 rfl rfl) qq71 :)
     have qq75 := fun (qq38 : ¬Tropic.Good qq4 true false qq12) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq73) (Tropic.Step.sign_cover _ _ qq38)
     have qq77 := Tropic.Lin.ofZero _ _ true qq15 _ (@Tropic.Lin.rzPlus qq4 qq22 _ (@Tropic.Lin.radd qq4 qq22 qq15 _ (Tropic.spot_intro qq4 qq22 23 qq15 55 rfl rfl) a _ (@Tropic.spot_intro qq4 qq22 24 a 55 rfl rfl) y _
       (@Tropic.spot_intro qq4 qq22 25 y 55 rfl rfl) (@Tropic.Op.subRow qq4 y a)) _ (@Tropic.Lin.radd qq4 qq22 qq21 _ (@Tropic.spot_intro qq4 qq22 26 qq21 55 rfl rfl) y _ (@Tropic.spot_intro qq4 qq22 25 y 55 rfl rfl) a _
       (@Tropic.spot_intro qq4 qq22 24 a 55 rfl rfl) (@Tropic.Op.subRow qq4 a y)))
     have qq78 := @Iff.mp _ (Tropic.Good qq4 true true qq21) (Tropic.Op.leSub qq4 a y) ya
     have qq79 := Tropic.Lin.ofGood _ _ _ qq15 _ _ _ (Tropic.spot_intro qq4 qq22 26 qq21 55 rfl rfl) qq78
     have qq80 := Tropic.Lin.plus _ _ _ _ _ qq77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 26))) qq79
     have qq82 := fun (qq76 : ¬Tropic.Good qq4 true false qq15) => Tropic.Lin.finish qq4 qq22 true qq15 false (Tropic.Pack.spot (Nat.pow 55 23)) (Tropic.spot_intro qq4 qq22 23 qq15 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 23)) (Tropic.Pack.spot (Nat.pow 55 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 26))
       (Tropic.Pack.spot (Nat.pow 55 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 24))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 26)))) qq80 0 (@Tropic.checked qq4 qq22 _ 55 rfl rfl) qq76
     have qq83 := Tropic.Step.prod_sign qq4 qq12 qq15 qq16 rfl false false (Classical.byContradiction qq75) (Classical.byContradiction qq82)
     have qq84 := fun (qq37 : Tropic.Promo qq4 false qq6 qq16) => Tropic.Step.promo_sign _ _ _ _ qq37 qq83
     have qq85 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq22 11 qq16 55 rfl rfl) qq84
     have qq86 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq6 _ qq36) (Tropic.Pack.spot (Nat.pow 55 11)) qq85
     have qq88 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v g) qq5 qq17) (@Iff.refl _) (maxe _ endpt)
     let qq89 := Tropic.Step.two qq4
     have qq91 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq4 qq22 1 qq5 55 rfl rfl)
     have qq92 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ qq91)
     have qq93 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (@Tropic.Mag.negUnit qq4 qq22 _ (@Tropic.Mag.ofMul qq4 qq22 ε _ (Tropic.spot_intro qq4 qq22 2 ε 55 rfl rfl) δ _ (@Tropic.spot_intro qq4 qq22 3 δ 55 rfl rfl) qq6 _
       (Tropic.spot_intro qq4 qq22 4 qq6 55 rfl rfl) rfl (Tropic.Step.prod_nz qq4 ε δ qq6 rfl qq55 qq60)))
     have qq94 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq4 qq22 2 ε 55 rfl rfl) _ _ (Tropic.spot_intro qq4 qq22 5 (ε⁻¹) 55 rfl rfl) rfl qq55
     have qq95 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ qq94
     have qq96 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq92 3) _ (Tropic.Mag.plus _ _ _ _ qq93 _ qq95)
     have qq99 := fun (qq97 : Tropic.Good qq4 false false ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good qq4 true true ε) (Tropic.Op.ltNot qq4 qq51 ε) p (@Iff.mp _ _ (Tropic.Step.inv_good qq4 ε (ε⁻¹) rfl true true)
       (@Tropic.Step.of_zero qq4 _ _ qq97))
     have qq100 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq22 5 (ε⁻¹) 55 rfl rfl) _ _ (Tropic.spot_intro qq4 qq22 1 qq5 55 rfl rfl) em qq99 (Tropic.Mag.rootMark qq4 (Scale.v g))
     have qq101 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq4 qq22 3 δ 55 rfl rfl) _ _ (Tropic.spot_intro qq4 qq22 6 (δ⁻¹) 55 rfl rfl) rfl qq60
     have qq102 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ qq101
     have qq105 := fun (qq103 : Tropic.Good qq4 false false δ⁻¹) => @Iff.mp (0 < δ) (¬Tropic.Good qq4 true true δ) (Tropic.Op.ltNot qq4 qq51 δ) d0 (@Iff.mp _ _ (Tropic.Step.inv_good qq4 δ (δ⁻¹) rfl true true)
       (@Tropic.Step.of_zero qq4 _ _ qq103))
     have qq106 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq22 6 (δ⁻¹) 55 rfl rfl) _ _ (Tropic.spot_intro qq4 qq22 1 qq5 55 rfl rfl) dm qq105 (Tropic.Mag.rootMark qq4 (Scale.v g))
     have qq110 := fun (qq87 : Tropic.Promo qq4 true qq6 qq17) => have qq90 := (Tropic.Step.cmp_link _ qq89 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq87) (Tropic.Step.prod_nz qq4 ε δ qq6 rfl qq55 qq60) :);
       have qq107 := (Tropic.Mag.weak _ _ _ qq89 _ _ (Tropic.spot_intro qq4 qq22 4 qq6 55 rfl rfl) _ _ (Tropic.spot_intro qq4 qq22 15 qq17 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq87) (Tropic.Step.prod_nz qq4 ε δ qq6 rfl qq55 qq60)
       (Tropic.Mag.twoMark qq4 (Scale.v g)) :); have qq108 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq100 _ qq102) _ (Tropic.Mag.plus _ _ _ _ qq106 _ qq107) :); have qq109 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq4 qq22 15 qq17 55 rfl rfl) _ _ (Tropic.spot_intro qq4 qq22 1 qq5 55 rfl rfl) qq88 qq90 _ (Tropic.Mag.plus _ _ _ _ qq96 _ qq108) (@Tropic.checked qq4 qq22 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ qq109 :)
     have qq111 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq22 15 qq17 55 rfl rfl) qq110
     have qq112 := Tropic.Lin.ofGood _ _ true qq6 false _ _ (@Tropic.spot_intro qq4 qq22 14 _ 55 rfl rfl) (@Tropic.Op.maxX qq4 _ qq51)
     have qq113 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15))) qq111 (Tropic.Pack.spot (Nat.pow 55 14)) qq112
     have qq115 := Tropic.Lin.ofGood _ _ true qq6 false _ _ (@Tropic.spot_intro qq4 qq22 17 _ 55 rfl rfl) (Tropic.Op.maxX qq4 qq7 qq51)
     have qq117 := @Iff.mp _ (Tropic.Good qq4 true true qq19) (@Tropic.Op.leSub qq4 _ _) eq
     have qq118 := Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro qq4 qq22 20 qq19 55 rfl rfl) qq117
     have qq119 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 21))) qq45 4
     have qq120 := Tropic.Lin.plus qq4 qq22 true qq6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 20))) qq118 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 21))) 4) qq119
     have qq123 := fun (qq10 : ¬Tropic.Promo qq4 true qq6 qq8) => have qq114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq22 0 qq8 55 rfl rfl) qq10 :); have qq116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 55 0))) qq114 (Tropic.Pack.spot (Nat.pow 55 17)) qq115 :); have qq121 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq86 _ qq113) _ (Tropic.Lin.plus _ _ _ _ _ qq116 _ qq120) :);
       (Tropic.Lin.finish qq4 qq22 true qq6 true (Tropic.Pack.spot (Nat.pow 55 4)) (@Tropic.spot_intro qq4 _ 4 qq6 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 55 10)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot
          (Nat.pow 55 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 13)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 17)) (Tropic.Pack.spot (Nat.pow 55 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0)))))
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 2)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 20))
          (Tropic.Pack.spot (Nat.pow 55 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 21)) (Tropic.Pack.spot (Nat.pow 55 2)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4)))) 4))))) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.spot (Nat.pow 55 14)))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) (Tropic.Pack.spot (Nat.pow 55 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 20))) (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 55 21))) 4)))) qq121 2 (@Tropic.checked qq4 qq22 _ 55 rfl rfl) qq71 :)
     have qq124 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq123)
     have qq125 := Tropic.Step.cmp_link _ qq89 _ _ qq124 (Tropic.Step.prod_nz qq4 ε δ qq6 rfl qq55 qq60)
     have qq126 := Tropic.Mag.plus _ _ _ _ qq96 _ (@Tropic.Mag.plus qq4 qq22 _ _ (Tropic.Mag.plus _ _ _ _ qq100 _ qq102) _ (@Tropic.Mag.plus qq4 qq22 _ _ qq106 _ (@Tropic.Mag.weak qq4 qq22 _ qq89 qq6 _
       (Tropic.spot_intro qq4 qq22 4 qq6 55 rfl rfl) qq8 _ (Tropic.spot_intro qq4 qq22 0 qq8 55 rfl rfl) qq124 (Tropic.Step.prod_nz qq4 ε δ qq6 rfl qq55 qq60) (Tropic.Mag.twoMark qq4 (Scale.v g)))))
     have qq127 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 55 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 55 rfl rfl) qq9 qq125 _ qq126 (@Tropic.checked qq4 qq22 _ 55 rfl rfl)
     have qq128 := fun (qq1 : ¬False) => Tropic.Mag.finish _ _ qq127
     exact Classical.byContradiction qq128)
  · have en : y - (y - δ) ≤ δ := by (set_option backward.isDefEq.respectTransparency false in
                                     have qq4 := fun (qq1 : ¬y - (y - δ) ≤ δ) => have qq2 : (δ : (Obj.El (fixed ℝ))) < (y - (y - δ)) := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination qq2 : (0 : (Obj.El (fixed ℝ))) < 0) :)
                                     exact Classical.byContradiction qq4)
    have ax : a ≤ y - δ := by (set_option backward.isDefEq.respectTransparency false in
                               have qq5 := fun (qq1 : ¬a ≤ y - δ) => have qq2 : (δ : (Obj.El (fixed ℝ))) < (y - a) := ((not_le.mp near) :); have qq3 : ((y - δ) : (Obj.El (fixed ℝ))) < a := ((not_le.mp qq1) :);
                                 (lt_irrefl _ (by linear_combination qq2 + qq3 : (0 : (Obj.El (fixed ℝ))) < 0) :)
                               exact Classical.byContradiction qq5)
    have xy : y - δ ≤ y := by (set_option backward.isDefEq.respectTransparency false in
                               have qq4 := fun (qq1 : ¬y - δ ≤ y) => have qq2 : ((ieval t z) : (Obj.El (fixed ℝ))) < (y - δ) := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination d0 + qq2 : (0 : (Obj.El (fixed ℝ))) < 0) :)
                               exact Classical.byContradiction qq4)
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
     let qq4 := Tropic.Step.one qq3
     let qq5 := y - δ
     let qq6 := Scale.R.val (f a qq5)
     let qq7 := Scale.R.val (f qq5 y)
     let qq8 := Scale.R.val (f a y) - (qq6 + qq7)
     let qq9 := max qq8 0
     have qq10 := @Iff.mp _ (¬Tropic.Cmp qq3 (Scale.v g) qq4 qq9) (@Iff.refl _) (add _ _ ax xy yb)
     let qq12 := ε * δ
     have qq13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq14 := 2 * ε
     let qq15 := qq14 * (qq5 - a)
     let qq16 := qq6 - qq15
     let qq17 := qq14 * (y - a)
     let qq18 := Scale.R.val (f a y) - qq17
     let qq19 := qq16 - qq18
     let qq20 := max qq19 0
     let qq21 := qq7 - qq12
     let qq22 := max qq21 0
     let qq23 := Tropic.Op.mul qq3 δ ε
     let qq24 : (Tropic.Basis qq3) := { base := 55, env := Tropic.fork qq3 14 (Tropic.fork qq3 6 (Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => qq9) (Tropic.fork qq3 1 (fun h => qq4) fun h => ε)) (Tropic.fork qq3 4 (Tropic.fork qq3 3
                                          (fun h => δ) fun h => qq12) (Tropic.fork qq3 5 (fun h => ε⁻¹) fun h => δ⁻¹))) (Tropic.fork qq3 10 (Tropic.fork qq3 8 (Tropic.fork qq3 7 (fun h => qq16) fun h => qq15) (Tropic.fork qq3 9 (fun h =>
                                          qq6) fun h => qq18)) (Tropic.fork qq3 12 (Tropic.fork qq3 11 (fun h => qq17) fun h => Scale.R.val (f a y)) (Tropic.fork qq3 13 (fun h => qq19) fun h => Tropic.Op.sub qq3 qq20 qq19))))
                                          (Tropic.fork qq3 21 (Tropic.fork qq3 17 (Tropic.fork qq3 15 (fun h => qq20) (Tropic.fork qq3 16 (fun h => qq21) fun h => qq7)) (Tropic.fork qq3 19 (Tropic.fork qq3 18 (fun h =>
       Tropic.Op.sub qq3 qq22 qq21) fun h => qq22) (Tropic.fork qq3 20 (fun h => qq6 + qq7) fun h => qq8))) (Tropic.fork qq3 25 (Tropic.fork qq3 23 (Tropic.fork qq3 22 (fun h => Tropic.Op.sub qq3 qq9 qq8) fun h => Tropic.Op.mul qq3
       (qq5 - a) qq14) (Tropic.fork qq3 24 (fun h => Tropic.Op.mul qq3 (y - a) qq14) fun h => qq23)) (Tropic.fork qq3 27 (Tropic.fork qq3 26 (fun h => Tropic.Op.mul qq3 qq14 a) fun h => Tropic.Op.mul qq3 qq5 qq14) (Tropic.fork qq3 28
       (fun h => Tropic.Op.mul qq3 qq14 y) fun h => Tropic.Op.mul qq3 qq14 δ)))) }
     have qq25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq24 7 qq16 55 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 8 qq15 55 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 9 qq6 55 rfl rfl) (Tropic.Op.subRow qq3 qq6 qq15)
     have qq26 := Tropic.spot_intro qq3 qq24 12 (Scale.R.val (f a y)) 55 rfl rfl
     have qq27 := Tropic.Lin.radd qq3 qq24 qq18 (Tropic.Pack.spot (Nat.pow 55 10)) (Tropic.spot_intro qq3 qq24 10 qq18 55 rfl rfl) qq17 (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.spot_intro qq3 qq24 11 qq17 55 rfl rfl) (Scale.R.val (f a y))
       (Tropic.Pack.spot (Nat.pow 55 12)) qq26 (Tropic.Op.subRow qq3 (Scale.R.val (f a y)) qq17)
     have qq28 := Tropic.Lin.rzNeg qq3 qq24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 10)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) qq27
     have qq29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq24 13 qq19 55 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 10 qq18 55 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 7 qq16 55 rfl rfl) (Tropic.Op.subRow qq3 qq16 qq18)
     have qq30 := Tropic.Lin.rzPlus _ _ _ qq29 _ (@Tropic.Lin.rzNeg qq3 qq24 _ (@Tropic.Lin.radd qq3 qq24 _ _ (@Tropic.spot_intro qq3 qq24 14 _ 55 rfl rfl) qq19 _ (Tropic.spot_intro qq3 qq24 13 qq19 55 rfl rfl) qq20 _
       (@Tropic.spot_intro qq3 qq24 15 qq20 55 rfl rfl) (@Tropic.Op.subRow qq3 qq20 qq19)))
     have qq31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq25 _ qq28) _ qq30
     have qq32 := Tropic.Lin.radd qq3 qq24 qq21 (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.spot_intro qq3 qq24 16 qq21 55 rfl rfl) qq12 (Tropic.Pack.spot (Nat.pow 55 4)) (Tropic.spot_intro qq3 qq24 4 qq12 55 rfl rfl) qq7 (Tropic.Pack.spot
       (Nat.pow 55 17)) (Tropic.spot_intro qq3 qq24 17 qq7 55 rfl rfl) (Tropic.Op.subRow qq3 qq7 qq12)
     have qq33 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq3 qq24 _ _ (@Tropic.spot_intro qq3 qq24 18 _ 55 rfl rfl) qq21 _ (Tropic.spot_intro qq3 qq24 16 qq21 55 rfl rfl) qq22 _ (@Tropic.spot_intro qq3 qq24 19 qq22 55 rfl rfl)
       (@Tropic.Op.subRow qq3 qq22 qq21))
     have qq34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq32 _ qq33) _ (@Tropic.Lin.rzPlus qq3 qq24 _ (@Tropic.Lin.radd qq3 qq24 qq6 _ (Tropic.spot_intro qq3 qq24 9 qq6 55 rfl rfl) qq7 _
       (Tropic.spot_intro qq3 qq24 17 qq7 55 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq24 20 _ 55 rfl rfl) rfl) _ (@Tropic.Lin.radd qq3 qq24 qq8 _ (@Tropic.spot_intro qq3 qq24 21 qq8 55 rfl rfl) _ _
       (@Tropic.spot_intro qq3 qq24 20 _ 55 rfl rfl) _ _ qq26 (@Tropic.Op.subRow qq3 _ _)))
     have qq35 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req qq3 qq24 qq15 _ (Tropic.spot_intro qq3 qq24 8 qq15 55 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq24 23 _ 55 rfl rfl) (@Tropic.Expand.root qq3 qq14 _ qq15 _ rfl
       (@Tropic.Expand.insComm qq3 qq14 _)))
     have qq36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq3 qq24 _ (@Tropic.Lin.radd qq3 qq24 _ _ (@Tropic.spot_intro qq3 qq24 22 _ 55 rfl rfl) qq8 _ (@Tropic.spot_intro qq3 qq24 21 qq8 55 rfl rfl) qq9 _
       (@Tropic.spot_intro qq3 qq24 0 qq9 55 rfl rfl) (@Tropic.Op.subRow qq3 qq9 qq8))) _ qq35
     have qq37 := Tropic.Expand.root qq3 ε δ qq12 qq23 rfl (Tropic.Expand.insComm qq3 ε δ)
     have qq38 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro qq3 qq24 4 qq12 55 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 25 qq23 55 rfl rfl) qq37
     have qq39 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ qq38) 2
     have qq40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req qq3 qq24 qq17 _ (Tropic.spot_intro qq3 qq24 11 qq17 55 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq24 24 _ 55 rfl rfl) (@Tropic.Expand.root qq3 qq14 _ qq17 _ rfl
       (@Tropic.Expand.insComm qq3 qq14 _))) _ qq39
     have qq41 := Tropic.spot_intro qq3 qq24 23 (Tropic.Op.mul qq3 (qq5 - a) qq14) 55 rfl rfl
     have qq42 := Tropic.spot_intro qq3 qq24 26 (Tropic.Op.mul qq3 qq14 a) 55 rfl rfl
     have qq43 := Tropic.spot_intro qq3 qq24 27 (Tropic.Op.mul qq3 qq5 qq14) 55 rfl rfl
     have qq44 := Tropic.Expand.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq3 qq5 a) rfl (Tropic.Expand.insComm qq3 a qq14)
     have qq45 := Tropic.Lin.radd _ _ _ _ qq41 _ _ qq42 _ _ qq43 qq44
     have qq46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq45) _ (@Tropic.Lin.radd qq3 qq24 _ _ (@Tropic.spot_intro qq3 qq24 24 _ 55 rfl rfl) _ _ qq42 _ _ (@Tropic.spot_intro qq3 qq24 28 _ 55 rfl rfl)
       (@Tropic.Expand.sub qq3 y a _ qq14 _ _ (@Tropic.Op.subRow qq3 y a) (@Tropic.Expand.insComm qq3 y qq14) (Tropic.Expand.insComm qq3 a qq14)))
     have qq47 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq3 qq24 _ _ qq43 _ _ (@Tropic.spot_intro qq3 qq24 29 _ 55 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq24 28 _ 55 rfl rfl) (@Tropic.Expand.sub qq3 y δ qq5 qq14 _ _
       (@Tropic.Op.subRow qq3 y δ) (@Tropic.Expand.insComm qq3 y qq14) (@Tropic.Expand.insComm qq3 δ qq14)))
     have qq48 := Tropic.Op.scaleMul qq3 2 ε qq14 1 2 rfl (Tropic.Op.castRow qq3 2)
     have qq49 := Tropic.Expand.scale qq3 ε qq14 δ qq23 1 2 qq48 (Tropic.Expand.insComm qq3 ε δ)
     have qq50 := Tropic.spot_intro qq3 qq24 29 (Tropic.Op.mul qq3 qq14 δ) 55 rfl rfl
     have qq51 := Tropic.Lin.rscale _ _ _ _ qq50 _ _ (Tropic.spot_intro qq3 qq24 25 qq23 55 rfl rfl) _ _ qq49
     have qq52 := Tropic.Lin.rzPlus _ _ _ qq46 _ (Tropic.Lin.rzPlus _ _ _ qq47 _ qq51)
     have qq53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq36 _ qq40) _ qq52
     have qq54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq31 _ qq34) _ qq53
     have qq56 := @Iff.mp _ (¬Tropic.Cmp qq3 (Scale.v g) qq4 qq20) (@Iff.refl _) (maxe _ (step _ near))
     let qq58 := Tropic.Step.zero qq3
     have qq62 := fun (qq57 : Tropic.Good qq3 false false ε) => have qq59 := (Iff.mpr (Tropic.Step.inv_good qq3 ε (ε⁻¹) rfl false false) qq57 :); have qq60 := (Iff.mp (Tropic.Step.inv_good qq3 ε (ε⁻¹) rfl true true) (Tropic.Step.of_zero qq3
       (ε⁻¹) true qq59) :); (@Iff.mp (0 < ε) (¬Tropic.Good qq3 true true ε) (Tropic.Op.ltNot qq3 qq58 ε) p qq60 :)
     have qq67 := fun (qq63 : Tropic.Good qq3 false false δ) => have qq64 := (Iff.mpr (Tropic.Step.inv_good qq3 δ (δ⁻¹) rfl false false) qq63 :); have qq65 := (Iff.mp (Tropic.Step.inv_good qq3 δ (δ⁻¹) rfl true true) (Tropic.Step.of_zero qq3
       (δ⁻¹) true qq64) :); (@Iff.mp (0 < δ) (¬Tropic.Good qq3 true true δ) (Tropic.Op.ltNot qq3 qq58 δ) d0 qq65 :)
     let qq68 := Tropic.Step.two qq3
     have qq70 := Tropic.Mag.ofOne qq3 qq24 (Tropic.Pack.spot (Nat.pow 55 1)) (Tropic.spot_intro qq3 qq24 1 qq4 55 rfl rfl)
     have qq71 := Tropic.Mag.negUnit qq3 qq24 (Tropic.Pack.spot (Nat.pow 55 1)) qq70
     have qq72 := Tropic.Mag.ofUnit qq3 qq24 (Scale.v g) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))) qq71
     have qq73 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (@Tropic.Mag.negUnit qq3 qq24 _ (@Tropic.Mag.ofMul qq3 qq24 ε _ (@Tropic.spot_intro qq3 qq24 2 ε 55 rfl rfl) δ _ (@Tropic.spot_intro qq3 qq24 3 δ 55 rfl rfl) qq12 _
       (Tropic.spot_intro qq3 qq24 4 qq12 55 rfl rfl) rfl (Tropic.Step.prod_nz qq3 ε δ qq12 rfl qq62 qq67)))
     have qq74 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq3 qq24 2 ε 55 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 5 (ε⁻¹) 55 rfl rfl) rfl qq62
     have qq75 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ qq74
     have qq76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq72 3) _ (Tropic.Mag.plus _ _ _ _ qq73 _ qq75)
     have qq79 := fun (qq77 : Tropic.Good qq3 false false ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good qq3 true true ε) (Tropic.Op.ltNot qq3 qq58 ε) p (@Iff.mp _ _ (Tropic.Step.inv_good qq3 ε (ε⁻¹) rfl true true)
       (@Tropic.Step.of_zero qq3 _ _ qq77))
     have qq80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq24 5 (ε⁻¹) 55 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 1 qq4 55 rfl rfl) em qq79 (Tropic.Mag.rootMark qq3 (Scale.v g))
     have qq81 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq3 qq24 3 δ 55 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 6 (δ⁻¹) 55 rfl rfl) rfl qq67
     have qq82 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ qq81
     have qq85 := fun (qq83 : Tropic.Good qq3 false false δ⁻¹) => @Iff.mp (0 < δ) (¬Tropic.Good qq3 true true δ) (Tropic.Op.ltNot qq3 qq58 δ) d0 (@Iff.mp _ _ (Tropic.Step.inv_good qq3 δ (δ⁻¹) rfl true true)
       (@Tropic.Step.of_zero qq3 _ _ qq83))
     have qq86 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq24 6 (δ⁻¹) 55 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 1 qq4 55 rfl rfl) dm qq85 (Tropic.Mag.rootMark qq3 (Scale.v g))
     have qq90 := fun (qq55 : Tropic.Promo qq3 true qq12 qq20) => have qq69 := (Tropic.Step.cmp_link _ qq68 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq55) (Tropic.Step.prod_nz qq3 ε δ qq12 rfl qq62 qq67) :);
       have qq87 := (Tropic.Mag.weak _ _ _ qq68 _ _ (Tropic.spot_intro qq3 qq24 4 qq12 55 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 15 qq20 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq55) (Tropic.Step.prod_nz qq3 ε δ qq12 rfl qq62 qq67)
       (Tropic.Mag.twoMark qq3 (Scale.v g)) :); have qq88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq80 _ qq82) _ (Tropic.Mag.plus _ _ _ _ qq86 _ qq87) :); have qq89 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq3 qq24 15 qq20 55 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 1 qq4 55 rfl rfl) qq56 qq69 _ (Tropic.Mag.plus _ _ _ _ qq76 _ qq88) (@Tropic.checked qq3 qq24 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ qq89 :)
     have qq91 := Tropic.Lin.ofNotPromo qq3 qq24 qq12 true qq20 (Tropic.Pack.spot (Nat.pow 55 15)) (Tropic.spot_intro qq3 qq24 15 qq20 55 rfl rfl) qq90
     have qq92 := Tropic.spot_intro qq3 qq24 14 (Tropic.Op.sub qq3 qq20 qq19) 55 rfl rfl
     have qq93 := Tropic.Lin.ofGood _ _ true qq12 false _ _ qq92 (Tropic.Op.maxX qq3 qq19 qq58)
     have qq94 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15))) qq91 (Tropic.Pack.spot (Nat.pow 55 14)) qq93
     have qq95 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq12 _ qq54) _ qq94
     have qq97 := @Iff.mp _ (¬Tropic.Cmp qq3 (Scale.v g) qq4 qq22) (@Iff.refl _) (hsmall _ _ ax xy yb en)
     have qq101 := fun (qq96 : Tropic.Promo qq3 true qq12 qq22) => have qq98 := (Tropic.Step.cmp_link _ qq68 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq96) (Tropic.Step.prod_nz qq3 ε δ qq12 rfl qq62 qq67) :);
       have qq99 := (Tropic.Mag.plus _ _ _ _ qq76 _ (@Tropic.Mag.plus qq3 qq24 _ _ (Tropic.Mag.plus _ _ _ _ qq80 _ qq82) _ (@Tropic.Mag.plus qq3 qq24 _ _ qq86 _ (@Tropic.Mag.weak qq3 qq24 _ qq68 qq12 _
       (Tropic.spot_intro qq3 qq24 4 qq12 55 rfl rfl) qq22 _ (Tropic.spot_intro qq3 qq24 19 qq22 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq96) (Tropic.Step.prod_nz qq3 ε δ qq12 rfl qq62 qq67) (Tropic.Mag.twoMark qq3 (Scale.v g))))) :);
       have qq100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq24 19 qq22 55 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 1 qq4 55 rfl rfl) qq97 qq98 _ qq99 (@Tropic.checked qq3 qq24 _ 55 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq100 :)
     have qq102 := Tropic.Lin.ofNotPromo qq3 qq24 qq12 true qq22 (Tropic.Pack.spot (Nat.pow 55 19)) (Tropic.spot_intro qq3 qq24 19 qq22 55 rfl rfl) qq101
     have qq103 := Tropic.spot_intro qq3 qq24 18 (Tropic.Op.sub qq3 qq22 qq21) 55 rfl rfl
     have qq104 := Tropic.Lin.ofGood _ _ true qq12 false _ _ qq103 (Tropic.Op.maxX qq3 qq21 qq58)
     have qq105 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))) qq102 (Tropic.Pack.spot (Nat.pow 55 18)) qq104
     have qq107 := Tropic.spot_intro qq3 qq24 22 (Tropic.Op.sub qq3 qq9 qq8) 55 rfl rfl
     have qq108 := Tropic.Lin.ofGood _ _ true qq12 false _ _ qq107 (Tropic.Op.maxX qq3 qq8 qq58)
     have qq114 := fun (qq112 : ¬Tropic.Good qq3 true false ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good qq3 true true ε) (Tropic.Op.ltNot qq3 qq58 ε) p (@Iff.mp _ _ (Tropic.Step.inv_good qq3 ε (ε⁻¹) rfl true true)
       (@Tropic.Step.sign_cover qq3 _ qq112))
     have qq115 := Iff.mp (Tropic.Step.inv_good qq3 ε (ε⁻¹) rfl true false) (Classical.byContradiction qq114)
     have qq118 := fun (qq116 : ¬Tropic.Good qq3 true false δ⁻¹) => @Iff.mp (0 < δ) (¬Tropic.Good qq3 true true δ) (Tropic.Op.ltNot qq3 qq58 δ) d0 (@Iff.mp _ _ (Tropic.Step.inv_good qq3 δ (δ⁻¹) rfl true true)
       (@Tropic.Step.sign_cover qq3 _ qq116))
     have qq119 := Iff.mp (Tropic.Step.inv_good qq3 δ (δ⁻¹) rfl true false) (Classical.byContradiction qq118)
     have qq120 := Tropic.Step.prod_sign qq3 ε δ qq12 rfl false false qq115 qq119
     have qq122 := fun (qq111 : Tropic.Good qq3 true true qq12) => Tropic.Step.prod_nz qq3 ε δ qq12 rfl qq62 qq67 (Tropic.Step.sign_zero _ _ qq120 qq111)
     have qq124 := fun (qq11 : ¬Tropic.Promo qq3 true qq12 qq9) => have qq106 := (Tropic.Lin.ofNotPromo qq3 qq24 qq12 true qq9 (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro qq3 qq24 0 qq9 55 rfl rfl) qq11 :);
       have qq109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) qq106 (Tropic.Pack.spot (Nat.pow 55 22)) qq108 :); have qq110 := (Tropic.Lin.plus qq3 qq24 true qq12 (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.spot (Nat.pow 55 18))) qq105 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) (Tropic.Pack.spot (Nat.pow 55 22))) qq109 :);
       (Tropic.Lin.finish qq3 qq24 true qq12 true (Tropic.Pack.spot (Nat.pow 55 4)) (@Tropic.spot_intro qq3 _ 4 qq12 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 55 10)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot
          (Nat.pow 55 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 13))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 55 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 55 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.spot (Nat.pow 55 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19)))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 55 21)) (Tropic.Pack.spot (Nat.pow 55 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 55 22)) (Tropic.Pack.spot (Nat.pow 55 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 8)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 55 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 24)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 55 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 25))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 23))
          (Tropic.Pack.spot (Nat.pow 55 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 24)) (Tropic.Pack.spot (Nat.pow 55 26))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 55 28))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 27)) (Tropic.Pack.spot (Nat.pow 55 29))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 55 28))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 25)) 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 55 15))) (Tropic.Pack.spot (Nat.pow 55 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.spot (Nat.pow 55 18))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 55 0))) (Tropic.Pack.spot (Nat.pow 55 22))))) (Tropic.Lin.plus _ _ _ _ _ qq95 _ qq110) 0 (@Tropic.checked qq3 qq24 _ 55 rfl rfl) qq122 :)
     have qq125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq124)
     have qq126 := Tropic.Step.cmp_link _ qq68 _ _ qq125 (Tropic.Step.prod_nz qq3 ε δ qq12 rfl qq62 qq67)
     have qq127 := Tropic.Mag.plus _ _ _ _ qq76 _ (@Tropic.Mag.plus qq3 qq24 _ _ (Tropic.Mag.plus _ _ _ _ qq80 _ qq82) _ (@Tropic.Mag.plus qq3 qq24 _ _ qq86 _ (@Tropic.Mag.weak qq3 qq24 _ qq68 qq12 _
       (Tropic.spot_intro qq3 qq24 4 qq12 55 rfl rfl) qq9 _ (Tropic.spot_intro qq3 qq24 0 qq9 55 rfl rfl) qq125 (Tropic.Step.prod_nz qq3 ε δ qq12 rfl qq62 qq67) (Tropic.Mag.twoMark qq3 (Scale.v g)))))
     have qq128 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 55 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 55 rfl rfl) qq10 qq126 _ qq127 (@Tropic.checked qq3 qq24 _ 55 rfl rfl)
     have qq129 := fun (qq1 : ¬False) => Tropic.Mag.finish _ _ qq128
     exact Classical.byContradiction qq129)


set_option maxHeartbeats 4000000 in
theorem telescope_quadratic {f : ℝˢ → ℝˢ → G.R} (hG : g ≤ G) (hab : a ≤ b) (hb : g.Mod (b-a))
    (C : ℝˢ) (c : g.Mod C)
    (add : ∀ x y : ℝˢ, a ≤ x → x ≤ y → y ≤ b →
      (f a y).val ≤ₐ[g.v] (f a x).val + (f x y).val)
    (small : ∀ x y : ℝˢ, a ≤ x → x ≤ y → y ≤ b →
      (f x y).val ≤ₐ[g.v] C * (y-x)^2)
    (lf : Legal (f a)) :
    (f a b).val ≤ₐ[g.v] 0 := by
  apply telescope_interval (lf := by exact fun I => lf I) hG hab hb add
  intro ε p q em
  let δ := ε/(|C|+1)
  have d0 : 0 < δ := by unfold δ; (set_option backward.isDefEq.respectTransparency false in
                                   let qq2 := fixed ℝ
                                   let qq3 := |C| + 1
                                   have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let qq5 : (Cash.Proof.Setup (Obj.El qq2)) := { f := instFieldHy, o := instLinearOrderHy, h := qq4 }
                                   let qq6 := qq3⁻¹
                                   have qq7 := @Cash.Proof.epsL (Obj.El qq2) qq5 (Cash.Proof.pre qq6 1 Cash.Proof.eps)
                                   have qq8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL ε _ _ _ 1 qq7) (@Eq.refl Bool true)
                                   have qq9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq5 ε) (@Cash.Proof.normAtom (Obj.El qq2) qq5 qq6) qq8
                                   have qq10 := Eq.trans (@Cash.Rules.div_rule (Obj.El qq2) qq5 ε qq3) qq9
                                   have qq11 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 (Cash.Proof.pre ε 1 (Cash.Proof.pre qq6 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El qq2) qq5) (Cash.Proof.normNeg _ _ _ qq10 qq11) (@Cash.Proof.azl _ _ _)
                                   have qq14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El qq2) qq5) (@Cash.Proof.azl (Obj.El qq2) qq5 Cash.Proof.z)
                                   have qq15 := @Cash.Proof.azr (Obj.El qq2) qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                                   have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq5 ε) qq14 qq15
                                   have qq17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq16 p
                                   have qq20 := fun (qq18 : 0 < qq6) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ qq6 _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq5 qq6) (@Cash.Proof.normNeg _ _ _ _ _
                                     (@Cash.Proof.normZero (Obj.El qq2) qq5) (@Cash.Proof.azl (Obj.El qq2) qq5 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) qq18
                                   have qq22 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   let qq23 := Cash.Proof.pre |C| 1 Cash.Proof.eps
                                   have qq24 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have qq25 := Cash.Proof.both _ _ _ _ _ _ _ qq22 qq24 (@Cash.Proof.azl (Obj.El qq2) qq5 Cash.Proof.z)
                                   have qq26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normOne _ _) (@Cash.Proof.ajs _ _ _ _)) qq25
                                   let qq27 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq23)
                                   have qq28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El qq2) qq5) qq26 (@Cash.Proof.azl (Obj.El qq2) qq5 qq27)
                                   have qq30 := fun (qq21 : qq3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq28 qq21
                                   have qq31 := And.right (@Cash.Rules.inv_rule (Obj.El qq2) qq5 qq3)
                                   have qq33 := @Cash.Proof.hpos (Obj.El qq2) qq5 (⟨1, 0, 0⟩) rfl
                                   have qq34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El qq2) qq5) (@Cash.Proof.azl (Obj.El qq2) qq5 Cash.Proof.z)
                                   have qq35 := @Cash.Proof.azr (Obj.El qq2) qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq23)
                                   have qq36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq5 (|C|)) qq34 qq35
                                   have qq37 := And.left (@Cash.Rules.abs_rule (Obj.El qq2) qq5 C)
                                   have qq38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq36 qq37
                                   have qq39 := @Cash.Proof.aj (Obj.El qq2) qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq23)
                                   have qq40 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have qq41 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 qq23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have qq42 := Cash.Proof.both _ _ _ _ _ _ _ qq40 qq41 (@Cash.Proof.azl (Obj.El qq2) qq5 Cash.Proof.z)
                                   have qq44 := fun (qq32 : Cash.Proof.Holds Cash.Proof.Kind.ge qq27) => have qq43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq32 (Cash.Proof.hadd _ _ _ _ _ qq33 qq38 qq39) qq42 :);
                                     (Cash.Proof.hfalse qq43 :)
                                   have qq45 := Or.resolve_right (Or.imp qq20 qq30 (And.left (And.right qq31))) qq44
                                   have qq47 := fun (qq1 : ¬0 < ε / qq3) => have qq13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq12 (Cash.Proof.negLT _ _ _ qq1) :); have qq46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq13
                                     (Cash.Proof.hmul _ _ _ _ _ qq17 qq45 qq8) (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse qq46 :)
                                   exact Classical.byContradiction qq47)
  have d1 : δ ≤ 1 := by unfold δ; (set_option backward.isDefEq.respectTransparency false in
                                   let qq2 := fixed ℝ
                                   let qq3 := |C| + 1
                                   have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let qq5 : (Cash.Proof.Setup (Obj.El qq2)) := { f := instFieldHy, o := instLinearOrderHy, h := qq4 }
                                   have qq6 := And.right (@Cash.Rules.abs_rule (Obj.El qq2) qq5 C)
                                   let qq7 := Cash.Proof.pre C 1 Cash.Proof.eps
                                   have qq8 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq5 C) qq8
                                   let qq10 := Cash.Proof.pre |C| 1 Cash.Proof.eps
                                   let qq11 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
                                   have qq12 := @Cash.Proof.ajs (Obj.El qq2) qq5 qq11 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
                                   have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq5 (|C|)) qq9 qq12
                                   have qq14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq13 (And.left qq6)
                                   let qq16 := qq3⁻¹
                                   have qq18 := fun (qq15 : 0 < qq16) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ qq16 _ _ _ _ (@Cash.Proof.normAtom _ _ qq16) (@Cash.Proof.normNeg _ _ _ _ _
                                     (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) qq15
                                   have qq20 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have qq21 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have qq22 := Cash.Proof.both _ _ _ _ _ _ _ qq20 qq21 (@Cash.Proof.azl (Obj.El qq2) qq5 Cash.Proof.z)
                                   have qq23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ qq11 _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq5 (|C|)) (@Cash.Proof.normOne _ _) (@Cash.Proof.ajs _ _ qq11 _)) qq22
                                   let qq24 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10)
                                   have qq25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El qq2) qq5) qq23 (@Cash.Proof.azl (Obj.El qq2) qq5 qq24)
                                   have qq27 := fun (qq19 : qq3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq25 qq19
                                   have qq28 := And.right (@Cash.Rules.inv_rule (Obj.El qq2) qq5 qq3)
                                   have qq30 := @Cash.Proof.hpos (Obj.El qq2) qq5 (⟨1, 0, 0⟩) rfl
                                   have qq31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El qq2) qq5) (@Cash.Proof.azl (Obj.El qq2) qq5 Cash.Proof.z)
                                   have qq32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq5 (|C|)) qq31 (@Cash.Proof.azr (Obj.El qq2) qq5 qq11)
                                   have qq33 := And.left (@Cash.Rules.abs_rule (Obj.El qq2) qq5 C)
                                   have qq34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq32 qq33
                                   have qq35 := @Cash.Proof.aj (Obj.El qq2) qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq11
                                   have qq36 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have qq37 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have qq38 := Cash.Proof.both _ _ _ _ _ _ _ qq36 qq37 (@Cash.Proof.azl (Obj.El qq2) qq5 Cash.Proof.z)
                                   have qq40 := fun (qq29 : Cash.Proof.Holds Cash.Proof.Kind.ge qq24) => have qq39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq29 (Cash.Proof.hadd _ _ _ _ _ qq30 qq34 qq35) qq38 :);
                                     (Cash.Proof.hfalse qq39 :)
                                   have qq41 := Or.resolve_right (Or.imp qq18 qq27 (And.left (And.right qq28))) qq40
                                   have qq42 := Cash.Proof.preR qq16 _ _ _ 1 (@Cash.Proof.epsR (Obj.El qq2) qq5 qq7)
                                   have qq43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq42 rfl
                                   let qq44 := Cash.Proof.pre qq16 1 Cash.Proof.eps
                                   have qq45 := Cash.Proof.preL (|C|) _ _ _ 1 (@Cash.Proof.epsL (Obj.El qq2) qq5 qq44)
                                   have qq46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq45 (@Eq.refl Bool true)
                                   let qq47 := Cash.Proof.pre qq16 1 qq7
                                   let qq48 := Cash.Proof.pre |C| 1 qq44
                                   let qq49 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq48
                                   have qq50 := @Cash.Proof.ajs (Obj.El qq2) qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq47) qq49
                                   have qq51 := Cash.Proof.hmul _ _ _ _ _ qq14 qq41 (Cash.Proof.mulL _ _ _ _ _ _ qq43 qq46 qq50)
                                   have qq54 := fun (qq52 : qq3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq25 qq52
                                   have qq56 := @Cash.Proof.ajs (Obj.El qq2) qq5 qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                   have qq57 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq5 (|C|)) (@Cash.Proof.normOne (Obj.El qq2) qq5) qq56
                                   have qq58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq5 qq44) rfl
                                   let qq59 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq44
                                   have qq60 := Cash.Proof.mulL _ _ _ _ _ _ qq58 qq46 (@Cash.Proof.aj (Obj.El qq2) qq5 qq59 qq49)
                                   have qq61 := Cash.Proof.normMul _ _ _ _ _ qq57 (@Cash.Proof.normAtom (Obj.El qq2) qq5 qq16) qq60
                                   have qq62 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have qq63 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 qq48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   let qq64 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq48
                                   have qq65 := @Cash.Proof.both (Obj.El qq2) _ qq59 qq49 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq44) qq64 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq62 qq63 (@Cash.Proof.azl (Obj.El qq2) qq5 Cash.Proof.z)
                                   have qq66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El qq2) qq5) (Cash.Proof.normNeg _ _ _ qq61 qq65) (@Cash.Proof.right0 _ _ _ qq64 _ _ _ (@Cash.Proof.aj _ _ _ _)
                                     (@Cash.Proof.aj _ _ _ qq64))
                                   have qq68 := fun (qq55 : qq3 * qq16 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq66 qq55
                                   have qq69 := Or.imp qq54 qq68 (And.right (And.right (And.right qq28)))
                                   have qq72 := fun (qq70 : Cash.Proof.Holds Cash.Proof.Kind.eq qq24) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ qq24 _ _ qq70 (Cash.Proof.hadd _ _ _ _ _ qq30 qq34 qq35) qq38)
                                   have qq73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq5 qq48) (@Eq.refl Bool true)
                                   have qq74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq5 Cash.Proof.eps) rfl
                                   have qq75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq5 qq44) (@Eq.refl Bool true)
                                   let qq76 : (Obj.El qq2) := Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps
                                   let qq77 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq44
                                   have qq78 := Cash.Proof.mulL _ _ _ _ _ _ qq74 qq75 (@Cash.Proof.aj (Obj.El qq2) qq5 qq76 qq77)
                                   let qq79 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq48
                                   have qq80 := @Cash.Proof.aj (Obj.El qq2) qq5 (Cash.Proof.node qq76 qq77) qq79
                                   have qq81 := Cash.Proof.heqMul _ _ _ (Or.resolve_left qq69 qq72) (Cash.Proof.mulL _ _ _ _ _ _ qq78 qq73 qq80)
                                   have qq82 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have qq83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq5 ε) qq82
                                   have qq84 := @Cash.Proof.aj (Obj.El qq2) qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                                   have qq85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El qq2) qq5) qq83 qq84
                                   have qq86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq85 q
                                   have qq87 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL (Obj.El qq2) qq5 qq44)
                                   have qq88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq87 rfl
                                   let qq89 := Cash.Proof.pre ε 1 qq44
                                   have qq90 := @Cash.Proof.aj (Obj.El qq2) qq5 qq59 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq89)
                                   have qq91 := Cash.Proof.hmul _ _ _ _ _ qq86 qq41 (Cash.Proof.mulL _ _ _ _ _ _ qq58 qq88 qq90)
                                   have qq92 := @Cash.Proof.hpos (Obj.El qq2) qq5 (⟨2, 0, 0⟩) rfl
                                   have qq93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq5 qq44) rfl
                                   have qq94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq5 qq89) (@Eq.refl Bool true)
                                   let qq95 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq44
                                   let qq96 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq89
                                   have qq97 := Cash.Proof.mulL _ _ _ _ _ _ qq93 qq94 (@Cash.Proof.aj (Obj.El qq2) qq5 qq95 qq96)
                                   have qq98 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq91 qq92 qq97
                                   have qq99 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have qq100 := @Cash.Proof.ajs (Obj.El qq2) qq5 qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
                                   have qq101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq5 (|C|)) (Cash.Proof.normNeg _ _ _ qq9 qq99) qq100
                                   have qq102 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq101 (And.left (And.right qq6))
                                   have qq103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq42 rfl
                                   let qq104 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq47
                                   have qq105 := Cash.Proof.mulL _ _ _ _ _ _ qq103 qq46 (@Cash.Proof.ajs (Obj.El qq2) qq5 qq104 qq49)
                                   have qq106 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq98 (Cash.Proof.hmul _ _ _ _ _ qq102 qq41 qq105) (@Cash.Proof.left0 _ _ qq95 qq96 _ _ _ (@Cash.Proof.aj _ _ qq95 _)
                                     (@Cash.Proof.aj _ _ _ qq96))
                                   have qq107 := @Cash.Proof.cLeaf (Obj.El qq2) qq5 qq44 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have qq108 := @Cash.Proof.left1 (Obj.El qq2) _ qq76 qq77 qq95 Cash.Proof.z qq76 qq107 (@Cash.Proof.azr (Obj.El qq2) qq5 qq76)
                                   have qq109 := @Cash.Proof.aLeaf (Obj.El qq2) qq5 qq48 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   let qq110 := Cash.Proof.node qq64 qq104
                                   have qq111 := @Cash.Proof.right0 (Obj.El qq2) _ qq49 qq104 qq79 qq64 qq110 qq109 (@Cash.Proof.aj (Obj.El qq2) qq5 qq64 qq104)
                                   have qq112 := Cash.Proof.both _ _ _ _ _ _ _ qq108 qq111 (@Cash.Proof.aj (Obj.El qq2) qq5 qq76 qq110)
                                   have qq113 := @Cash.Proof.aj (Obj.El qq2) qq5 (Cash.Proof.node qq76 qq110) qq96
                                   have qq114 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq81 qq106 (Cash.Proof.right0 _ _ _ _ _ qq112 qq113)
                                   have qq115 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Obj.El qq2) qq5) qq20
                                   have qq116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq87 rfl
                                   let qq117 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq89
                                   have qq118 := @Cash.Proof.normMul (Obj.El qq2) _ ε qq16 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)) qq59 qq117 (@Cash.Proof.normAtom (Obj.El qq2) qq5 ε) (@Cash.Proof.normAtom
                                     (Obj.El qq2) qq5 qq16) qq116
                                   have qq119 := Eq.trans (@Cash.Rules.div_rule (Obj.El qq2) qq5 ε qq3) qq118
                                   have qq120 := @Cash.Proof.ajs (Obj.El qq2) qq5 qq117 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                   have qq122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq5 Cash.Proof.eps) rfl
                                   have qq123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El qq2) qq5 qq89) rfl
                                   have qq124 := @Cash.Proof.aj (Obj.El qq2) qq5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq89)
                                   have qq128 := fun (qq1 : ¬ε / qq3 ≤ 1) => have qq121 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq119 qq115 qq120) (Cash.Proof.negLE _ _ _ qq1) :);
                                     have qq125 := (Cash.Proof.hmul _ _ _ _ _ qq121 qq92 (Cash.Proof.mulL _ _ _ _ _ _ qq122 qq123 qq124) :); have qq126 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq114 qq125
                                     (@Cash.Proof.both _ _ _ qq96 _ _ qq110 _ qq110 (@Cash.Proof.left0 _ _ qq76 qq110 _ _ qq110 (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ qq110)) (@Cash.Proof.cLeaf _ _ qq89 _ _
                                     (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ qq110)) :); have qq127 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq51 qq126 (@Cash.Proof.both _ _ qq49 _ qq64 qq104 _ _ _ qq63
                                     (@Cash.Proof.cLeaf _ _ qq47 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El qq2) qq5 Cash.Proof.z)) :); (Cash.Proof.hfalse qq127 :)
                                   exact Classical.byContradiction qq128)
  refine ⟨δ,d0,d1,by unfold δ; (set_option backward.isDefEq.respectTransparency false in
                                let qq2 := |C| + 1
                                let qq3 := ε / qq2
                                let qq4 := qq3⁻¹
                                have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let qq7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                let qq8 := Tropic.Step.two qq7
                                have qq11 := fun (qq9 : Tropic.Good qq7 false false ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good qq7 true true ε) (Tropic.Op.ltNot qq7 (Tropic.Step.zero qq7) ε) p (@Iff.mp _ _ (@Tropic.Step.inv_good qq7 ε _ rfl _ _)
                                  (@Tropic.Step.of_zero qq7 _ _ qq9))
                                let qq12 := Tropic.Step.one qq7
                                have qq13 := Tropic.Step.cmp_link qq7 (Scale.v g) (ε⁻¹) qq12 em qq11
                                let qq14 := Tropic.Op.neg qq7 C
                                let qq15 := Tropic.Op.sub qq7 |C| qq14
                                let qq16 : (Tropic.Basis qq7) := { base := 19, env := Tropic.fork qq7 5 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => C) (Tropic.fork qq7 1 (fun h => qq2) fun h => qq15)) (Tropic.fork qq7 3 (fun h => qq12)
                                                                     (Tropic.fork qq7 4 (fun h => qq4) fun h => Tropic.Op.inv qq7 qq2))) (Tropic.fork qq7 8 (Tropic.fork qq7 6 (fun h => ε) (Tropic.fork qq7 7 (fun h => qq3) fun h => ε⁻¹))
                                  (Tropic.fork qq7 10 (Tropic.fork qq7 9 (fun h => qq14) fun h => Tropic.Step.zero qq7) (Tropic.fork qq7 11 (fun h => Tropic.Op.sub qq7 |C| C) fun h => |C|))) }
                                have qq17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq16 3 qq12 19 rfl rfl)
                                have qq18 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ qq17)
                                have qq40 := fun (qq36 : Tropic.Good qq7 false false ε) => have qq37 := (Iff.mpr (Tropic.Step.inv_good qq7 ε (ε⁻¹) rfl false false) qq36 :); have qq38 := (Iff.mp (Tropic.Step.inv_good qq7 ε
                                  (ε⁻¹) rfl true true) (Tropic.Step.of_zero qq7 (ε⁻¹) true qq37) :); (@Iff.mp (0 < ε) (¬Tropic.Good qq7 true true ε) (Tropic.Op.ltNot qq7 (Tropic.Step.zero qq7) ε) p qq38 :)
                                have qq41 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq7 qq16 6 ε 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 8 (ε⁻¹) 19 rfl rfl) rfl qq40
                                have qq42 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ qq41
                                have qq44 := Tropic.checked qq7 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))))) 19 rfl rfl
                                have qq48 := Tropic.spot_intro qq7 qq16 10 (Tropic.Step.zero qq7) 19 rfl rfl
                                have qq49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq16 9 qq14 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 0 C 19 rfl rfl) _ _ qq48 (Tropic.Op.negRow qq7 C)
                                have qq50 := Tropic.spot_intro qq7 qq16 11 (Tropic.Op.sub qq7 |C| C) 19 rfl rfl
                                have qq51 := Tropic.Lin.radd _ _ _ _ qq50 _ _ (Tropic.spot_intro qq7 qq16 0 C 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 12 (|C|) 19 rfl rfl) (Tropic.Op.subRow qq7 (|C|) C)
                                have qq52 := Tropic.Lin.rzPlus _ _ _ qq51 _ (@Tropic.Lin.rzNeg qq7 qq16 _ (@Tropic.Lin.radd qq7 qq16 qq15 _ (Tropic.spot_intro qq7 qq16 2 qq15 19 rfl rfl) qq14 _
                                  (Tropic.spot_intro qq7 qq16 9 qq14 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 12 (|C|) 19 rfl rfl) (@Tropic.Op.subRow qq7 _ qq14)))
                                have qq53 := Tropic.Lin.ofZero _ _ true qq15 _ (Tropic.Lin.rzPlus _ _ _ qq49 _ qq52)
                                have qq54 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero qq7)
                                have qq55 := Tropic.Lin.ofGood _ _ _ qq15 _ _ _ qq48 (Tropic.Step.of_zero _ _ false qq54)
                                have qq56 := Tropic.Lin.plus _ _ _ _ _ qq53 (Tropic.Pack.spot (Nat.pow 19 10)) qq55
                                have qq61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq16 _ (@Tropic.Lin.radd qq7 qq16 qq15 _ (Tropic.spot_intro qq7 qq16 2 qq15 19 rfl rfl) qq14 _ (Tropic.spot_intro qq7 qq16 9 qq14 19 rfl rfl) _ _
                                  (Tropic.spot_intro qq7 qq16 12 (|C|) 19 rfl rfl) (@Tropic.Op.subRow qq7 _ qq14))) _ (@Tropic.Lin.rzNeg qq7 qq16 _ (@Tropic.Lin.radd qq7 qq16 _ _ (Tropic.spot_intro qq7 qq16 12 (|C|) 19 rfl rfl) qq12 _
                                  (Tropic.spot_intro qq7 qq16 3 qq12 19 rfl rfl) qq2 _ (Tropic.spot_intro qq7 qq16 1 qq2 19 rfl rfl) rfl))
                                have qq62 := Tropic.Lin.ofZero _ _ false qq2 _ (Tropic.Lin.rzPlus _ _ _ qq49 _ qq61)
                                have qq63 := Tropic.Lin.ofGood _ _ false qq2 false _ _ qq48 rfl
                                have qq64 := Tropic.Lin.plus _ _ _ _ _ qq62 (Tropic.Pack.spot (Nat.pow 19 10)) qq63
                                have qq91 := Tropic.checked qq7 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                have qq93 := fun (qq1 : ¬Scale.Mod g qq4) => have qq24 := (fun (qq19 : Tropic.Good qq7 false false qq2) => have qq20 := (Iff.mpr (@Tropic.Step.inv_good qq7 qq2 _ rfl _ _) qq19 :);
                                  have qq21 := (Tropic.Step.prod_right _ ε _ qq3 (Tropic.Op.divRow qq7 ε qq2) qq20 :); have qq22 := (Iff.mpr (Tropic.Step.inv_good qq7 qq3 qq4 rfl false false) qq21 :); (Tropic.Step.cmp_z qq7
                                  (Scale.v g) qq4 qq12 qq1 qq22 :) :); have qq25 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq7 qq16 1 qq2 19 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq16 5 _ 19 rfl rfl) rfl qq24 :);
                                  have qq26 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ qq25 :); have qq29 := (fun (qq27 : Tropic.Good qq7 false false qq3) => Tropic.Step.cmp_z qq7 (Scale.v g) qq4 qq12 qq1 (@Iff.mpr _ _
                                  (Tropic.Step.inv_good qq7 qq3 qq4 rfl false false) qq27) :); have qq30 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq16 6 ε 19 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq16 5 _ 19 rfl rfl) _ _
                                  (Tropic.spot_intro qq7 qq16 7 qq3 19 rfl rfl) (Tropic.Op.divRow qq7 ε qq2) qq29 :); have qq31 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ qq30) :);
                                  have qq32 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq7 qq16 7 qq3 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 4 qq4 19 rfl rfl) rfl qq29 :); have qq33 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _
                                  (Tropic.Mag.negUnit _ _ _ qq32) :); have qq34 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq18 _ qq26) _ (Tropic.Mag.plus _ _ _ _ qq31 _ qq33) :); have qq46 := (fun
                                  (qq5 : Tropic.Cmp qq7 qq8 qq2 C) => have qq35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq16 0 C 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 3 qq12 19 rfl rfl) c
                                  (Tropic.Step.cmp_link _ _ _ _ qq5 qq24) (Tropic.Mag.rootMark qq7 (Scale.v g)) :); have qq43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq35 _ qq42) _ (@Tropic.Mag.plus qq7 qq16 _ _
                                  (@Tropic.Mag.weak qq7 qq16 _ _ _ _ (Tropic.spot_intro qq7 qq16 8 (ε⁻¹) 19 rfl rfl) qq12 _ (Tropic.spot_intro qq7 qq16 3 qq12 19 rfl rfl) em qq11 (Tropic.Mag.rootMark qq7 (Scale.v g))) _
                                  (@Tropic.Mag.weak qq7 qq16 _ qq8 qq2 _ (Tropic.spot_intro qq7 qq16 1 qq2 19 rfl rfl) C _ (Tropic.spot_intro qq7 qq16 0 C 19 rfl rfl) qq5 qq24 (@Tropic.Mag.twoMark qq7 _))) :);
                                  have qq45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq16 3 qq12 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 4 qq4 19 rfl rfl) qq1 qq13 _ (Tropic.Mag.plus _ _ _ _ qq34 _ qq43) qq44 :);
                                  (Tropic.Mag.finish _ _ qq45 :) :); have qq69 := (fun (qq65 : Tropic.Cmp qq7 qq8 qq2 qq12) => have qq66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq7 qq16 _ _ qq33 _ qq42) _
                                  (@Tropic.Mag.plus qq7 qq16 _ _ (@Tropic.Mag.weak qq7 qq16 _ _ _ _ (Tropic.spot_intro qq7 qq16 8 (ε⁻¹) 19 rfl rfl) qq12 _ (Tropic.spot_intro qq7 qq16 3 qq12 19 rfl rfl) em qq11 (Tropic.Mag.rootMark qq7
                                  (Scale.v g))) _ (@Tropic.Mag.weak qq7 qq16 _ qq8 qq2 _ (Tropic.spot_intro qq7 qq16 1 qq2 19 rfl rfl) qq12 _ (Tropic.spot_intro qq7 qq16 3 qq12 19 rfl rfl) qq65 qq24 (@Tropic.Mag.twoMark qq7 _))) :);
                                  have qq67 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq7 qq16 _ _ qq18 _ (@Tropic.Mag.plus qq7 qq16 _ _ qq26 _ qq31)) _ qq66 :); have qq68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                  (Tropic.spot_intro qq7 qq16 3 qq12 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 4 qq4 19 rfl rfl) qq1 qq13 _ qq67 (@Tropic.checked qq7 qq16 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq68 :) :);
                                  have qq70 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq16 3 qq12 19 rfl rfl) qq69 :); have qq71 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                  (Tropic.spot_intro qq7 qq16 0 C 19 rfl rfl) qq46 :); have qq76 := (fun (qq60 : ¬Tropic.Cmp qq7 qq8 qq2 qq15) => have qq72 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                  (Tropic.spot_intro qq7 qq16 2 qq15 19 rfl rfl) qq60 :); have qq73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) qq71 (Tropic.Pack.spot (Nat.pow 19 2)) qq72 :);
                                  have qq74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) qq70 _ qq73 :); (Tropic.Lin.finish qq7 qq16 false qq2 false (Tropic.Pack.spot (Nat.pow 19 1))
                                  (Tropic.spot_intro qq7 qq16 1 qq2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 0)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 9)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 1))))))) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))
                                  (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Lin.plus _ _ _ _ _ qq64 _ qq74) 0 (@Tropic.checked qq7 qq16 _ 19 rfl rfl) qq24 :) :); have qq78 := (fun (qq59 : ¬Tropic.Good qq7 false false
                                  (Tropic.Op.sub qq7 |C| C)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq76) qq24 (Tropic.Op.maxComp qq7 C qq14 qq59) :); have qq79 := (Tropic.Step.of_zero _ _ true
                                  (Classical.byContradiction qq78) :); have qq84 := (fun (qq81 : Tropic.Good qq7 true true qq15) => have qq82 := (Tropic.Step.sign_zero _ qq15 (Tropic.Op.maxY qq7 C qq14) qq81 :);
                                  (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq76) qq24 qq82 :) :); have qq86 := (fun (qq47 : ¬Tropic.Promo qq7 true qq15 C) => have qq57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                  (Tropic.spot_intro qq7 qq16 0 C 19 rfl rfl) qq47 :); have qq58 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) qq57 2 :); have qq80 := (Tropic.Lin.plus _ _ _ _ _ qq58
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ qq15 _ _ _ qq50 qq79) :); (Tropic.Lin.finish qq7 qq16 true qq15 true (Tropic.Pack.spot (Nat.pow 19 2))
                                  (Tropic.spot_intro qq7 qq16 2 qq15 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 0)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 19 12))))))) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))
                                  (Tropic.Lin.plus _ _ _ _ _ qq56 _ qq80) 0 (@Tropic.checked qq7 qq16 _ 19 rfl rfl) qq84 :) :); have qq87 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq86) :);
                                  have qq88 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq76) qq24 :); have qq89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq16 1 qq2 19 rfl rfl) _ _
                                  (Tropic.spot_intro qq7 qq16 2 qq15 19 rfl rfl) (Classical.byContradiction qq76) qq24 (Tropic.Mag.rootMark qq7 qq8) :); have qq90 := (Tropic.Mag.weak _ _ _ qq8 _ _
                                  (Tropic.spot_intro qq7 qq16 2 qq15 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 0 C 19 rfl rfl) qq87 qq88 (Tropic.Mag.rootMark qq7 qq8) :); have qq92 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                  (Tropic.spot_intro qq7 qq16 0 C 19 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 1 qq2 19 rfl rfl) qq46 (Tropic.Step.cmp_link _ qq8 _ _ qq87 qq88) _ (Tropic.Mag.plus _ _ _ _ qq89 _ qq90) qq91 :);
                                  (Tropic.Mag.finish _ _ qq92 :)
                                exact Classical.byContradiction qq93),?_⟩
  intro x y h1 h2 h3 h4
  have cost : C*(y-x) ≤ ε := by (set_option backward.isDefEq.respectTransparency false in
                                 let qq2 := fixed ℝ
                                 let qq4 := |C| + 1
                                 have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let qq6 : (Cash.Proof.Setup (Obj.El qq2)) := { f := instFieldHy, o := instLinearOrderHy, h := qq5 }
                                 have qq7 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 let qq8 := Cash.Proof.pre |C| 1 Cash.Proof.eps
                                 have qq9 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq10 := Cash.Proof.both _ _ _ _ _ _ _ qq7 qq9 (@Cash.Proof.azl (Obj.El qq2) qq6 Cash.Proof.z)
                                 have qq11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normOne _ _) (@Cash.Proof.ajs _ _ _ _)) qq10
                                 let qq12 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8)
                                 have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El qq2) qq6) qq11 (@Cash.Proof.azl (Obj.El qq2) qq6 qq12)
                                 have qq15 := fun (qq3 : qq4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq13 qq3
                                 let qq17 := qq4⁻¹
                                 let qq18 := Cash.Proof.pre qq17 1 Cash.Proof.eps
                                 have qq19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq6 qq18) (@Eq.refl Bool true)
                                 have qq20 := Cash.Proof.preL (|C|) _ _ _ 1 (@Cash.Proof.epsL (Obj.El qq2) qq6 qq18)
                                 have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq20 (@Eq.refl Bool true)
                                 let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq18
                                 let qq23 := Cash.Proof.pre |C| 1 qq18
                                 let qq24 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq23
                                 have qq25 := Cash.Proof.mulL _ _ _ _ _ _ qq19 qq21 (@Cash.Proof.aj (Obj.El qq2) qq6 qq22 qq24)
                                 have qq26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normOne (Obj.El qq2) qq6) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAtom
                                   (Obj.El qq2) qq6 qq17) qq25
                                 have qq27 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq28 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq29 := @Cash.Proof.both (Obj.El qq2) _ qq22 qq24 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq18) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq23) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq27 qq28 (@Cash.Proof.azl
                                   (Obj.El qq2) qq6 Cash.Proof.z)
                                 have qq30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El qq2) qq6) (Cash.Proof.normNeg _ _ _ qq26 qq29) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                 have qq32 := fun (qq16 : qq4 * qq17 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq30 qq16
                                 have qq33 := And.right (@Cash.Rules.inv_rule (Obj.El qq2) qq6 qq4)
                                 have qq34 := Or.imp qq15 qq32 (And.right (And.right (And.right qq33)))
                                 have qq36 := @Cash.Proof.hpos (Obj.El qq2) qq6 (⟨1, 0, 0⟩) rfl
                                 have qq37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El qq2) qq6) (@Cash.Proof.azl (Obj.El qq2) qq6 Cash.Proof.z)
                                 let qq38 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                                 have qq39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq6 (|C|)) qq37 (@Cash.Proof.azr (Obj.El qq2) qq6 qq38)
                                 have qq40 := And.left (@Cash.Rules.abs_rule (Obj.El qq2) qq6 C)
                                 have qq41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq39 qq40
                                 have qq42 := @Cash.Proof.aj (Obj.El qq2) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq38
                                 have qq43 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq44 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq45 := Cash.Proof.both _ _ _ _ _ _ _ qq43 qq44 (@Cash.Proof.azl (Obj.El qq2) qq6 Cash.Proof.z)
                                 have qq47 := fun (qq35 : Cash.Proof.Holds Cash.Proof.Kind.eq qq12) => have qq46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq35 (Cash.Proof.hadd _ _ _ _ _ qq36 qq41 qq42) qq45 :);
                                   (Cash.Proof.hfalse qq46 :)
                                 let qq48 := Cash.Proof.pre ε 1 Cash.Proof.eps
                                 have qq49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq6 qq48) rfl
                                 have qq50 := @Cash.Proof.preR (Obj.El qq2) _ ε qq18 Cash.Proof.eps qq18 1 (@Cash.Proof.epsR (Obj.El qq2) qq6 qq18)
                                 have qq51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq50 (@Eq.refl Bool true)
                                 let qq52 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq48
                                 let qq53 := Cash.Proof.pre ε 1 qq18
                                 let qq54 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq53
                                 have qq55 := Cash.Proof.mulL _ _ _ _ _ _ qq49 qq51 (@Cash.Proof.ajs (Obj.El qq2) qq6 qq52 qq54)
                                 have qq56 := @Cash.Proof.preR (Obj.El qq2) _ ε qq23 Cash.Proof.eps qq23 1 (@Cash.Proof.epsR (Obj.El qq2) qq6 qq23)
                                 have qq57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq56 (@Eq.refl Bool true)
                                 let qq58 := Cash.Proof.pre ε 1 qq23
                                 have qq59 := @Cash.Proof.ajs (Obj.El qq2) qq6 (Cash.Proof.node qq54 qq52) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq58)
                                 have qq60 := Cash.Proof.heqMul _ _ _ (Or.resolve_left qq34 qq47) (Cash.Proof.mulL _ _ _ _ _ _ qq55 qq57 qq59)
                                 have qq61 := And.right (@Cash.Rules.abs_rule (Obj.El qq2) qq6 C)
                                 have qq62 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 (Cash.Proof.pre C 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq6 C) qq62
                                 have qq64 := @Cash.Proof.ajs (Obj.El qq2) qq6 qq38 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
                                 have qq65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq6 (|C|)) qq63 qq64
                                 have qq66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq65 (And.left qq61)
                                 have qq67 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL (Obj.El qq2) qq6 qq18)
                                 have qq68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq67 rfl
                                 let qq69 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq53
                                 have qq70 := @Cash.Proof.normMul (Obj.El qq2) _ ε qq17 qq52 qq22 qq69 (@Cash.Proof.normAtom (Obj.El qq2) qq6 ε) (@Cash.Proof.normAtom (Obj.El qq2) qq6 qq17) qq68
                                 have qq71 := Eq.trans (@Cash.Rules.div_rule (Obj.El qq2) qq6 ε qq4) qq70
                                 have qq72 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 let qq73 := Cash.Proof.pre x 1 Cash.Proof.eps
                                 have qq74 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 qq73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq75 := Cash.Proof.both _ _ _ _ _ _ _ qq72 qq74 (@Cash.Proof.azl (Obj.El qq2) qq6 Cash.Proof.z)
                                 have qq76 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 qq73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq6 x) qq76
                                 have qq78 := @Cash.Proof.aj (Obj.El qq2) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq73)
                                 have qq79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq6 y) qq77 qq78
                                 have qq80 := Cash.Proof.normSub _ _ _ _ _ qq71 (Cash.Proof.normNeg _ _ _ qq79 qq75) (@Cash.Proof.right1 _ _ _ _ qq69 _ _ (@Cash.Proof.aj _ _ qq69 _) (@Cash.Proof.aj _ _ _ _))
                                 have qq81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq80 h4
                                 have qq82 := @Cash.Proof.epsL (Obj.El qq2) qq6 (Cash.Proof.pre y 1 Cash.Proof.eps)
                                 have qq83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 qq82) rfl
                                 have qq84 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL (Obj.El qq2) qq6 qq73)
                                 have qq85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq84 rfl
                                 have qq86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR _ _ ε _ qq18 _ 1 (@Cash.Proof.preL _ _ C _ qq18 qq18 1 (@Cash.Proof.epsL (Obj.El qq2) qq6 qq18))) rfl
                                 let qq87 := Cash.Proof.pre ε 1 (Cash.Proof.pre C 1 qq18)
                                 let qq88 := Cash.Proof.pre C 1 qq73
                                 let qq89 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq88
                                 have qq90 := @Cash.Proof.ajs (Obj.El qq2) qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq87) qq89
                                 have qq91 := Cash.Proof.mulR _ _ _ _ _ _ qq83 (Cash.Proof.mulR _ _ _ _ _ _ qq86 qq85 qq90) (@Cash.Proof.aj _ _ _ _)
                                 have qq92 := Cash.Proof.preR y _ _ _ 1 (@Cash.Proof.epsR (Obj.El qq2) qq6 qq8)
                                 have qq93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq92 rfl
                                 have qq94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR ε _ _ _ 1 qq20) rfl
                                 have qq95 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Obj.El qq2) qq6 qq8)
                                 have qq96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq95 rfl
                                 let qq97 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq58
                                 let qq98 := Cash.Proof.pre x 1 qq8
                                 have qq99 := @Cash.Proof.aj (Obj.El qq2) qq6 qq97 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq98)
                                 let qq100 := Cash.Proof.pre y 1 qq8
                                 have qq101 := @Cash.Proof.ajs (Obj.El qq2) qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq100) (Cash.Proof.node qq97 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq98))
                                 have qq102 := Cash.Proof.mulR _ _ _ _ _ _ qq93 (Cash.Proof.mulR _ _ _ _ _ _ qq94 qq96 qq99) qq101
                                 have qq103 := Cash.Proof.mulL _ _ _ _ _ _ qq91 qq102 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ qq97 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ qq97 _))
                                   (@Cash.Proof.left1 _ _ qq89 _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ qq89 _)) (@Cash.Proof.aj _ _ _ _))
                                 have qq104 := @Cash.Proof.hpos (Obj.El qq2) qq6 (⟨1, 0, 1⟩) rfl
                                 have qq105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El qq2) qq6 qq58) (@Eq.refl Bool true)
                                 let qq106 := Cash.Proof.pre C 1 (Cash.Proof.pre y 1 Cash.Proof.eps)
                                 have qq107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El qq2) qq6 qq106) rfl
                                 have qq108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El qq2) qq6 qq98) rfl
                                 have qq109 := Cash.Proof.mulL _ _ _ _ _ _ qq107 qq108 (@Cash.Proof.aj _ _ _ _)
                                 let qq110 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq58
                                 let qq111 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq98
                                 have qq112 := @Cash.Proof.aj (Obj.El qq2) qq6 qq110 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ qq106) qq111)
                                 have qq113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El qq2) qq6 qq88) rfl
                                 have qq114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El qq2) qq6 qq100) rfl
                                 have qq115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El qq2) qq6 qq87) (@Eq.refl Bool true)
                                 let qq116 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq100
                                 let qq117 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq87
                                 have qq118 := Cash.Proof.mulL _ _ _ _ _ _ qq114 qq115 (@Cash.Proof.aj (Obj.El qq2) qq6 qq116 qq117)
                                 have qq119 := @Cash.Proof.aj (Obj.El qq2) qq6 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq88) (Cash.Proof.node qq116 qq117)
                                 have qq120 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq105 qq109 qq112) (Cash.Proof.mulL _ _ _ _ _ _ qq113 qq118 qq119) (@Cash.Proof.aj _ _ _ _)
                                 have qq121 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq66 qq81 qq103) qq104 qq120
                                 have qq122 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 qq48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq6 ε) qq122
                                 have qq124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 qq82) rfl
                                 have qq125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq84 rfl
                                 have qq126 := Cash.Proof.mulR _ _ _ _ _ _ qq124 qq125 (@Cash.Proof.aj _ _ _ qq89)
                                 have qq127 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq6 C) qq79 qq126
                                 let qq128 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq48
                                 have qq129 := @Cash.Proof.aj (Obj.El qq2) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq106) (Cash.Proof.node qq89 qq128)
                                 have qq130 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Obj.El qq2) qq6 qq89 qq128) qq129
                                 have qq132 := @Cash.Proof.aLeaf (Obj.El qq2) qq6 qq106 (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) rfl
                                 have qq133 := @Cash.Proof.aj (Obj.El qq2) qq6 (Cash.Proof.leaf ⟨3, 0, 1⟩ qq106) qq111
                                 let qq134 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 1⟩ qq106) qq111
                                 have qq135 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq132 qq133) (@Cash.Proof.aj (Obj.El qq2) qq6 qq110 qq134)
                                 have qq136 := @Cash.Proof.aLeaf (Obj.El qq2) qq6 qq88 (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨0, 3, 1⟩) rfl
                                 let qq137 := Cash.Proof.node qq128 qq117
                                 have qq138 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Obj.El qq2) qq6 qq117 qq128) (@Cash.Proof.aj (Obj.El qq2) qq6 qq116 qq137)
                                 let qq139 := Cash.Proof.leaf ⟨0, 3, 1⟩ qq88
                                 let qq140 := Cash.Proof.node qq116 qq137
                                 have qq141 := Cash.Proof.both _ _ _ _ _ _ _ qq136 qq138 (@Cash.Proof.aj (Obj.El qq2) qq6 qq139 qq140)
                                 have qq142 := @Cash.Proof.aj (Obj.El qq2) qq6 (Cash.Proof.node qq110 qq134) (Cash.Proof.node qq139 qq140)
                                 have qq144 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El qq2) qq6) (@Cash.Proof.azl (Obj.El qq2) qq6 Cash.Proof.z)
                                 have qq145 := Cash.Proof.normSub _ _ _ _ _ qq71 qq144 (@Cash.Proof.azr (Obj.El qq2) qq6 qq69)
                                 have qq146 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq145 d0
                                 have qq147 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 (Cash.Proof.pre C 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq148 := @Cash.Proof.ajs (Obj.El qq2) qq6 qq38 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
                                 have qq149 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq6 (|C|)) (Cash.Proof.normNeg _ _ _ qq63 qq147) qq148
                                 have qq150 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq149 (And.left (And.right qq61))
                                 have qq151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL C _ _ _ 1 qq82) rfl
                                 have qq152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR _ _ ε _ qq18 _ 1 (@Cash.Proof.preL _ _ C _ qq18 qq18 1 (@Cash.Proof.epsL (Obj.El qq2) qq6 qq18))) rfl
                                 have qq153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq84 rfl
                                 let qq154 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq88
                                 have qq155 := @Cash.Proof.ajs (Obj.El qq2) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq87) qq154
                                 have qq156 := Cash.Proof.mulR _ _ _ _ _ _ qq151 (Cash.Proof.mulR _ _ _ _ _ _ qq152 qq153 qq155) (@Cash.Proof.aj _ _ _ _)
                                 have qq157 := Cash.Proof.mulL _ _ _ _ _ _ qq156 qq102 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ qq97 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ qq97 _))
                                   (@Cash.Proof.left1 _ _ qq154 _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ qq154 _)) (@Cash.Proof.aj _ _ _ _))
                                 have qq158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El qq2) qq6 qq106) rfl
                                 have qq159 := Cash.Proof.mulL _ _ _ _ _ _ qq158 qq108 (@Cash.Proof.aj _ _ _ qq111)
                                 let qq160 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ qq106) qq111
                                 have qq161 := Cash.Proof.mulL _ _ _ _ _ _ qq105 qq159 (@Cash.Proof.aj (Obj.El qq2) qq6 qq110 qq160)
                                 have qq162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El qq2) qq6 qq88) rfl
                                 have qq163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El qq2) qq6 qq87) rfl
                                 let qq164 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq87
                                 have qq165 := Cash.Proof.mulL _ _ _ _ _ _ qq114 qq163 (@Cash.Proof.aj (Obj.El qq2) qq6 qq116 qq164)
                                 let qq166 := Cash.Proof.node qq116 qq164
                                 have qq167 := @Cash.Proof.aj (Obj.El qq2) qq6 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq88) qq166
                                 have qq168 := @Cash.Proof.aj (Obj.El qq2) qq6 (Cash.Proof.node qq110 qq160) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ qq88) qq166)
                                 have qq169 := Cash.Proof.mulL _ _ _ _ _ _ qq161 (Cash.Proof.mulL _ _ _ _ _ _ qq162 qq165 qq167) qq168
                                 have qq170 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq150 qq81 qq157) qq104 qq169
                                 have qq171 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq79 h2
                                 have qq172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL C _ _ _ 1 qq82) rfl
                                 have qq173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq84 rfl
                                 have qq174 := Cash.Proof.mulR _ _ _ _ _ _ qq172 qq173 (@Cash.Proof.aj _ _ _ qq154)
                                 have qq175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq92 rfl
                                 have qq176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq95 rfl
                                 have qq177 := Cash.Proof.mulR _ _ _ _ _ _ qq175 qq176 (@Cash.Proof.ajs _ _ _ _)
                                 have qq178 := @Cash.Proof.aj (Obj.El qq2) qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq106) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq98)
                                 have qq179 := @Cash.Proof.aj (Obj.El qq2) qq6 qq154 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq100)
                                 have qq180 := @Cash.Proof.aj (Obj.El qq2) qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq106) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq98)) (Cash.Proof.node qq154 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq100))
                                 have qq181 := Cash.Proof.mulL _ _ _ _ _ _ qq174 qq177 (Cash.Proof.both _ _ _ _ _ _ _ qq178 qq179 qq180)
                                 have qq182 := @Cash.Proof.aLeaf (Obj.El qq2) qq6 qq106 (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨0, 3, 1⟩) rfl
                                 have qq183 := @Cash.Proof.aLeaf (Obj.El qq2) qq6 qq98 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                 have qq184 := Cash.Proof.both _ _ _ _ _ _ _ qq182 qq183 (@Cash.Proof.aj _ _ _ _)
                                 let qq185 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 1⟩ qq106) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq98)
                                 have qq186 := Cash.Proof.left1 _ _ _ _ _ qq184 (@Cash.Proof.aj (Obj.El qq2) qq6 qq110 qq185)
                                 have qq187 := @Cash.Proof.aLeaf (Obj.El qq2) qq6 qq88 (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) rfl
                                 have qq188 := @Cash.Proof.aLeaf (Obj.El qq2) qq6 qq100 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
                                 let qq189 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq100
                                 have qq190 := Cash.Proof.left0 _ _ _ _ _ qq188 (@Cash.Proof.aj (Obj.El qq2) qq6 qq189 qq164)
                                 let qq191 := Cash.Proof.leaf ⟨3, 0, 1⟩ qq88
                                 let qq192 := Cash.Proof.node qq189 qq164
                                 have qq193 := Cash.Proof.both _ _ _ _ _ _ _ qq187 qq190 (@Cash.Proof.aj (Obj.El qq2) qq6 qq191 qq192)
                                 let qq194 := Cash.Proof.node qq110 qq185
                                 have qq195 := @Cash.Proof.aj (Obj.El qq2) qq6 qq194 (Cash.Proof.node qq191 qq192)
                                 have qq196 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq170 (Cash.Proof.hmul _ _ _ _ _ qq66 qq171 qq181) (Cash.Proof.both _ _ _ _ _ _ _ qq186 qq193 qq195)
                                 let qq197 := Cash.Proof.node qq69 qq191
                                 have qq198 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El qq2) qq6 qq69 qq191) (@Cash.Proof.aj (Obj.El qq2) qq6 qq197 qq192)
                                 have qq199 := @Cash.Proof.aj (Obj.El qq2) qq6 qq194 (Cash.Proof.node qq197 qq192)
                                 have qq200 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq146 qq196 (Cash.Proof.right1 _ _ _ _ _ qq198 qq199)
                                 have qq201 := @Cash.Proof.aLeaf (Obj.El qq2) qq6 qq58 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                 have qq202 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 qq106 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                 have qq203 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 qq98 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                 have qq204 := Cash.Proof.both _ _ _ _ _ _ _ qq202 qq203 (@Cash.Proof.azl (Obj.El qq2) qq6 Cash.Proof.z)
                                 have qq205 := Cash.Proof.both _ _ _ _ _ _ _ qq201 qq204 (@Cash.Proof.azr (Obj.El qq2) qq6 qq97)
                                 have qq206 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 qq88 (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                                 have qq207 := @Cash.Proof.right1 (Obj.El qq2) _ qq69 qq191 qq139 Cash.Proof.z qq69 qq206 (@Cash.Proof.azr (Obj.El qq2) qq6 qq69)
                                 have qq208 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 qq100 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                 have qq209 := @Cash.Proof.cLeaf (Obj.El qq2) qq6 qq87 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                 have qq210 := @Cash.Proof.left1 (Obj.El qq2) _ qq128 qq117 qq164 Cash.Proof.z qq128 qq209 (@Cash.Proof.azr (Obj.El qq2) qq6 qq128)
                                 have qq211 := @Cash.Proof.both (Obj.El qq2) _ qq116 qq137 qq189 qq164 Cash.Proof.z qq128 qq128 qq208 qq210 (@Cash.Proof.azl (Obj.El qq2) qq6 qq128)
                                 have qq212 := @Cash.Proof.both (Obj.El qq2) _ qq139 qq140 qq197 qq192 qq69 qq128 (Cash.Proof.node qq69 qq128) qq207 qq211 (@Cash.Proof.aj (Obj.El qq2) qq6 qq69 qq128)
                                 have qq213 := @Cash.Proof.aj (Obj.El qq2) qq6 qq97 (Cash.Proof.node qq69 qq128)
                                 have qq216 := fun (qq1 : ¬C * (y - x) ≤ ε) => have qq131 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq127 qq123 qq130) (Cash.Proof.negLE _ _ _ qq1) :);
                                   have qq143 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq121 qq131 (Cash.Proof.both _ _ _ _ _ _ _ qq135 qq141 qq142) :);
                                   have qq214 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq143 qq200 (Cash.Proof.both _ _ _ _ _ _ _ qq205 qq212 qq213) :);
                                   have qq215 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq60 qq214 (@Cash.Proof.both _ _ _ _ qq97 _ _ _ _ (@Cash.Proof.cLeaf _ _ qq58 _ _ (@Eq.refl Bool true))
                                   (@Cash.Proof.both _ _ qq54 qq52 qq69 qq128 _ _ _ (@Cash.Proof.cLeaf _ _ qq53 _ _ (@Eq.refl Bool true)) qq122 (@Cash.Proof.azl (Obj.El qq2) qq6 Cash.Proof.z)) (@Cash.Proof.azl
                                   (Obj.El qq2) qq6 Cash.Proof.z)) :); (Cash.Proof.hfalse qq215 :)
                                 exact Classical.byContradiction qq216)
  have : C * (y-x)^2 ≤ ε * δ := by (set_option backward.isDefEq.respectTransparency false in
                                    have qq4 := fun (qq1 : ¬C * (y - x) ^ 2 ≤ ε * δ) => have qq2 : ((ε * δ) : (Obj.El (fixed ℝ))) < (C * (y - x) ^ 2) := ((not_le.mp qq1) :);
                                      (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr p)) (sub_nonneg.mpr h4)) + qq2 + (mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr cost)) : (0 : (Obj.El (fixed ℝ))) < 0) :)
                                    exact Classical.byContradiction qq4)
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
   let qq4 := Tropic.Step.one qq3
   let qq5 := C * (y - x) ^ 2
   let qq6 := max (Scale.R.val (f x y) - qq5) 0
   have qq7 := @Iff.mp _ (¬Tropic.Cmp qq3 (Scale.v g) qq4 qq6) (@Iff.refl _) (small _ _ h1 h2 h3)
   let qq9 := Scale.R.val (f x y) - ε * δ
   let qq10 := max qq9 0
   let qq11 := Tropic.Step.zero qq3
   let qq12 := Tropic.Op.sub qq3 qq10 qq11
   let qq13 := Tropic.Op.sub qq3 qq10 qq9
   let qq14 := Tropic.Op.sub qq3 qq5 (ε * δ)
   let qq15 : (Tropic.Basis qq3) := { base := 25, env := Tropic.fork qq3 5 (Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => qq6) (Tropic.fork qq3 1 (fun h => qq4) fun h => qq10)) (Tropic.fork qq3 3 (fun h => qq12) (Tropic.fork qq3 4
                                        (fun h => qq9) fun h => ε * δ))) (Tropic.fork qq3 8 (Tropic.fork qq3 6 (fun h => Scale.R.val (f x y)) (Tropic.fork qq3 7 (fun h => qq13) fun h => qq11)) (Tropic.fork qq3 10 (Tropic.fork qq3 9
     (fun h => Scale.R.val (f x y) - qq5) fun h => qq5) (Tropic.fork qq3 11 (fun h => Tropic.Op.sub qq3 qq6 (Scale.R.val (f x y) - qq5)) fun h => qq14))) }
   have qq16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq15 7 qq13 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq15 4 qq9 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq15 2 qq10 25 rfl rfl) (Tropic.Op.subRow qq3 qq10 qq9)
   have qq17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq15 3 qq12 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq15 8 qq11 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq15 2 qq10 25 rfl rfl) (Tropic.Op.subRow qq3 qq10 qq11)
   have qq18 := Tropic.Lin.rzPlus _ _ _ qq16 _ (Tropic.Lin.rzNeg _ _ _ qq17)
   have qq19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq3 _ _ (@Tropic.Lin.radd qq3 _ qq9 _ (@Tropic.spot_intro qq3 _ 4 qq9 25 rfl rfl) _ _ (@Tropic.spot_intro qq3 _ 5 _ 25 rfl rfl) _ _ (@Tropic.spot_intro qq3 _ 6 _ 25 rfl rfl)
     (@Tropic.Op.subRow qq3 _ _))) _ qq18
   have qq20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq15 12 qq14 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq15 5 (ε * δ) 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq15 10 qq5 25 rfl rfl) (Tropic.Op.subRow qq3 qq5 (ε * δ))
   have qq21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq3 qq15 _ (@Tropic.Lin.radd qq3 qq15 _ _ (@Tropic.spot_intro qq3 qq15 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq15 9 _ 25 rfl rfl) qq6 _
     (@Tropic.spot_intro qq3 qq15 0 qq6 25 rfl rfl) (@Tropic.Op.subRow qq3 qq6 _))) _ qq20
   have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq3 qq15 _ _ (@Tropic.spot_intro qq3 qq15 9 _ 25 rfl rfl) qq5 _ (@Tropic.spot_intro qq3 qq15 10 qq5 25 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq15 6 _ 25 rfl rfl)
     (@Tropic.Op.subRow qq3 _ qq5)) _ qq21
   have qq23 := Tropic.Lin.ofZero _ _ true qq12 _ (Tropic.Lin.rzPlus _ _ _ qq19 _ qq22)
   have qq24 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) qq11)
   have qq25 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (Tropic.spot_intro qq3 qq15 8 qq11 25 rfl rfl) qq24
   let qq28 := Tropic.Step.two qq3
   have qq32 := Tropic.Lin.ofGood _ _ false qq10 false _ _ (Tropic.spot_intro qq3 qq15 8 qq11 25 rfl rfl) rfl
   have qq36 := Tropic.checked qq3 qq15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
   have qq45 := @Iff.mp _ (Tropic.Good qq3 true true qq14) (Tropic.Op.leSub qq3 qq5 (ε * δ)) this
   have qq46 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (Tropic.spot_intro qq3 qq15 12 qq14 25 rfl rfl) qq45
   have qq47 := Tropic.Lin.ofGood _ _ true qq12 false _ _ (@Tropic.spot_intro qq3 qq15 11 _ 25 rfl rfl) (@Tropic.Op.maxX qq3 _ qq11)
   have qq48 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) qq47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) qq46
   have qq61 := Tropic.checked qq3 qq15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have qq63 := fun (qq1 : ¬AlmostLE (Scale.v g) (Scale.R.val (f x y)) (ε * δ)) => have qq30 := (fun (qq29 : ¬Tropic.Cmp qq3 (Scale.v g) qq4 qq10) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq29) :); have qq31 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq30) (Tropic.Step.cmp_z _ _ _ _ qq7) :); have qq38 := (fun (qq27 : ¬Tropic.Cmp qq3 qq28 qq10 qq12) => have qq33 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro qq3 qq15 3 qq12 25 rfl rfl) qq27 :); have qq34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) qq32 (Tropic.Pack.spot (Nat.pow 25 3)) qq33 :); have qq35 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero qq3 qq15 _ qq10 _ (Tropic.Lin.rzNeg _ _ _ qq17)) _ qq34 :); (Tropic.Lin.finish qq3 qq15 false qq10 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro qq3 qq15 2 qq10 25 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
     (Tropic.Pack.spot (Nat.pow 25 3)))) qq35 0 qq36 qq31 :) :); have qq40 := (fun (qq26 : ¬Tropic.Good qq3 false false qq13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq38) qq31 (Tropic.Op.maxComp qq3 qq9 qq11 qq26) :);
     have qq41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq40) :); have qq42 := (Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (Tropic.spot_intro qq3 qq15 7 qq13 25 rfl rfl) qq41 :); have qq43 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 8)) qq25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) qq42 :); have qq54 := (fun (qq51 : Tropic.Good qq3 true true qq12) => have qq52 := (Tropic.Step.sign_zero _ qq12
     (Tropic.Op.maxY qq3 qq9 qq11) qq51 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq38) qq31 qq52 :) :); have qq56 := (fun (qq8 : ¬Tropic.Promo qq3 true qq12 qq6) => have qq44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq3 qq15 0 qq6 25 rfl rfl) qq8 :); have qq49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) qq44 _ qq48 :); have qq50 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ qq23 _ qq43) _ qq49 :); (Tropic.Lin.finish qq3 qq15 true qq12 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro qq3 _ 3 qq12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
     (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))))) qq50 0
     (@Tropic.checked qq3 qq15 _ 25 rfl rfl) qq54 :) :); have qq57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq56) :); have qq58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq38) qq31 :);
     have qq59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq15 1 qq4 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq15 2 qq10 25 rfl rfl) (Classical.byContradiction qq30) (Tropic.Step.cmp_z _ _ _ _ qq7) (Tropic.Mag.rootMark qq3
     (Scale.v g)) :); have qq60 := (Tropic.Mag.plus _ _ _ _ qq59 _ (@Tropic.Mag.plus qq3 qq15 _ _ (@Tropic.Mag.weak qq3 qq15 _ qq28 qq10 _ (Tropic.spot_intro qq3 qq15 2 qq10 25 rfl rfl) qq12 _ (Tropic.spot_intro qq3 qq15 3 qq12 25 rfl rfl)
     (Classical.byContradiction qq38) qq31 (@Tropic.Mag.twoMark qq3 _)) _ (@Tropic.Mag.weak qq3 qq15 _ qq28 qq12 _ (Tropic.spot_intro qq3 qq15 3 qq12 25 rfl rfl) qq6 _ (Tropic.spot_intro qq3 qq15 0 qq6 25 rfl rfl) qq57 qq58
     (@Tropic.Mag.twoMark qq3 _))) :); have qq62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq15 0 qq6 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq15 1 qq4 25 rfl rfl) qq7
     (Tropic.Step.cmp_link _ qq28 _ _ qq57 qq58) _ qq60 qq61 :); (Tropic.Mag.finish _ _ qq62 :)
   exact Classical.byContradiction qq63)


theorem telescope_chunk {f : ℝˢ → ℝˢ → G.R} (hG : g ≤ G) (hab : a ≤ b) (hb : g.Mod (b-a))
    {d : ℝˢ} (d0 : 0 < d) (dm : g.Mod d⁻¹)
    (add : ∀ x y : ℝˢ, a ≤ x → x ≤ y → y ≤ b →
      (f a y).val ≤ₐ[g.v] (f a x).val + (f x y).val)
    (small : ∀ x y : ℝˢ, a ≤ x → x ≤ y → y ≤ b → y-x ≤ d →
      (f x y).val ≤ₐ[g.v] 0)
    (lf : Legal (f a)) :
    (f a b).val ≤ₐ[g.v] 0 := by
  apply telescope_interval (lf := by exact fun I => lf I) hG hab hb add
  intro ε p _ _
  refine ⟨min d 1,by (set_option backward.isDefEq.respectTransparency false in
                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                      let q6 := Tropic.Step.one q4
                      have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (min d 1)) fun h => min d 1) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                        Tropic.Op.sub q4 d (min d 1)) fun h => d)) }) 1 (min d 1) 7 rfl rfl
                      have q10 := Tropic.Lin.ofZero _ _ true d _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ q7 d _ (@Tropic.spot_intro q4 _ 4 d 7 rfl rfl) (@Tropic.Op.subRow q4 d _))
                      have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (min d 1)) fun h => min d 1) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                        Tropic.Op.sub q4 d (min d 1)) fun h => d)) }) 3 (Tropic.Op.sub q4 d (min d 1)) 7 rfl rfl
                      have q20 := fun (q16 : Tropic.Good q4 false false d) => have q17 := (Iff.mpr (Tropic.Step.inv_good q4 d (d⁻¹) rfl false false) q16 :); have q18 := (Iff.mp (Tropic.Step.inv_good q4 d (d⁻¹) rfl true true)
                        (Tropic.Step.of_zero q4 (d⁻¹) true q17) :); (@Iff.mp (0 < d) (¬Tropic.Good q4 true true d) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) d) d0 q18 :)
                      have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (min d 1)) fun h => min d 1) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                        Tropic.Op.sub q4 d (min d 1)) fun h => d)) }) 0 (Tropic.Op.sub q4 q6 (min d 1)) 7 rfl rfl
                      have q27 := fun (q1 : ¬0 < min d 1) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (min d 1)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :); have q8 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q7
                        (Classical.byContradiction q5) :); have q11 := (Tropic.Lin.ofGood _ _ _ d _ _ _ q7 (Classical.byContradiction q5) :); have q15 := (fun (q9 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) d (Tropic.Op.sub q4 d (min d 1))) =>
                        have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) :);
                        (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (min d 1)) fun h => min d 1) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 d
                        (min d 1)) fun h => d)) }) true d true (Tropic.Pack.spot (Nat.pow 7 4)) (@Tropic.spot_intro q4 _ 4 d 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
                        (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))))
                        (Tropic.Lin.plus _ _ _ _ _ q10 _ q13) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ d) d0) :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q20 :);
                        have q22 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q6 (min d 1)) true (Tropic.Op.minComp q4 d q6 q21) :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q8
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q23 q22) :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _
                        (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q24 :);
                        (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q25 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                      exact Classical.byContradiction q27),min_le_right ..,by (set_option backward.isDefEq.respectTransparency false in
                                                                               rename_i qi1
                                                                               let q2 := min d 1
                                                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                               let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                               let q6 := Tropic.Step.zero q5
                                                                               have q8 := fun (q3 : Tropic.Good q5 false false ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good q5 true true ε) (Tropic.Op.ltNot q5 q6 ε) p (@Iff.mp _ _
                                                                                 (@Tropic.Step.inv_good q5 ε _ rfl _ _) (@Tropic.Step.of_zero q5 _ _ q3))
                                                                               let q9 := Tropic.Step.one q5
                                                                               have q10 := Tropic.Step.cmp_link q5 (Scale.v g) (ε⁻¹) q9 qi1 q8
                                                                               have q12 := Tropic.Step.inv_good q5 q2 (q2⁻¹) rfl false false
                                                                               let q15 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2⁻¹) fun h => q2))
                                                                                                                  (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => d) fun h => d⁻¹) (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 d q2) fun h =>
                                                                                 Tropic.Op.sub q5 q9 q2)) }
                                                                               have q22 := fun (q18 : Tropic.Good q5 false false d) => have q19 := (Iff.mpr (Tropic.Step.inv_good q5 d (d⁻¹) rfl false false) q18 :); have q20 := (Iff.mp
                                                                                 (Tropic.Step.inv_good q5 d (d⁻¹) rfl true true) (Tropic.Step.of_zero q5 (d⁻¹) true q19) :);
                                                                                 (@Iff.mp (0 < d) (¬Tropic.Good q5 true true d) (Tropic.Op.ltNot q5 q6 d) d0 q20 :)
                                                                               have q23 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q15 3 d 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 (d⁻¹) 11 rfl rfl) rfl q22
                                                                               have q24 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ q23
                                                                               have q27 := fun (q25 : Tropic.Good q5 false false d⁻¹) => @Iff.mp (0 < d) (¬Tropic.Good q5 true true d) (Tropic.Op.ltNot q5 q6 d) d0 (@Iff.mp _ _
                                                                                 (Tropic.Step.inv_good q5 d (d⁻¹) rfl true true) (@Tropic.Step.of_zero q5 _ _ q25))
                                                                               have q28 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 4 (d⁻¹) 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q9 11 rfl rfl) dm q27
                                                                                 (Tropic.Mag.rootMark q5 (Scale.v g))
                                                                               let q33 := Tropic.Step.two q5
                                                                               have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 0 q9 11 rfl rfl)
                                                                               have q36 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q35) 2
                                                                               have q57 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                                               have q59 := fun (q1 : ¬Scale.Mod g q2⁻¹) => have q14 := (fun (q11 : Tropic.Good q5 false false q2) => Tropic.Step.cmp_z q5 (Scale.v g) (q2⁻¹) q9 q1
                                                                                 (Iff.mpr q12 q11) :); have q16 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 (q2⁻¹) 11 rfl rfl)
                                                                                 (@Eq.refl (Obj.El (fixed ℝ)) (q2⁻¹)) q14 :); have q17 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q16) :); have q39 := (fun
                                                                                 (q34 : Tropic.Promo q5 true q9 q2) => have q37 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.plus q5 q15 _ _ q17 _ (@Tropic.Mag.weak q5 q15 _ q33 q9 _
                                                                                 (Tropic.spot_intro q5 q15 0 q9 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) (@Tropic.Step.promo_cmp q5 q9 q2 _ q34) q10
                                                                                 (@Tropic.Mag.twoMark q5 _))) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1
                                                                                 (q2⁻¹) 11 rfl rfl) q1 q10 _ q37 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                 (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) q39 :); have q45 := (fun (q32 : ¬Tropic.Cmp q5 q33 q9 (Tropic.Op.sub q5 q9 q2)) =>
                                                                                 have q41 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q15 6 _ 11 rfl rfl) q32 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 11 2))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _
                                                                                 (@Tropic.Lin.ofZero q5 q15 _ q9 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 6 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) q9 _
                                                                                 (Tropic.spot_intro q5 q15 0 q9 11 rfl rfl) (@Tropic.Op.subRow q5 q9 q2))) _ q42 :); (Tropic.Lin.finish q5 q15 true q9 true (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                 (Tropic.spot_intro q5 q15 0 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot
                                                                                 (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 11 6))))) q43 0 (@Tropic.checked q5 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :) :); have q47 := (fun
                                                                                 (q31 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 d q2)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q10
                                                                                 (Tropic.Op.minComp q5 d q9 q31) :); have q48 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q47) :); have q49 := (Tropic.Lin.ofGood _ _ _ d _ _ _
                                                                                 (@Tropic.spot_intro q5 q15 5 _ 11 rfl rfl) q48 :); have q53 := (fun (q29 : ¬Tropic.Promo q5 true d q2) => have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                 (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) q29 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q30
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ d _
                                                                                 (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 5 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) d _
                                                                                 (Tropic.spot_intro q5 q15 3 d 11 rfl rfl) (@Tropic.Op.subRow q5 d q2))) _ q50 :); (Tropic.Lin.finish q5 q15 true d true (Tropic.Pack.spot (Nat.pow 11 3))
                                                                                 (Tropic.spot_intro q5 q15 3 d 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
                                                                                 (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 11 5))))) q51 0 (@Tropic.checked q5 q15 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q6 d) d0) :) :);
                                                                                 have q54 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53) :); have q55 := (Tropic.Mag.weak _ _ _ q33 _ _
                                                                                 (Tropic.spot_intro q5 q15 3 d 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q2 11 rfl rfl) q54 q22 (Tropic.Mag.twoMark q5 (Scale.v g)) :);
                                                                                 have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q24) _ (Tropic.Mag.plus _ _ _ _ q28 _ q55) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                 (Tropic.spot_intro q5 q15 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 (q2⁻¹) 11 rfl rfl) q1 q10 _ q56 q57 :); (Tropic.Mag.finish _ _ q58 :)
                                                                               exact Classical.byContradiction q59),?_⟩
  intro x y h1 h2 h3 h4
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (f x y)
   let q3 := min d 1
   let q4 := ε * q3
   have q5 := @min_le_left (Obj.El (fixed ℝ)) instLinearOrderHy d 1
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   let q9 := q2 - 0
   let q10 := max q9 0
   have q11 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v g) q8 q10) (@Iff.refl _) (small _ _ h1 h2 h3 (le_trans h4 q5))
   let q13 := Tropic.Step.zero q7
   let q14 := q2 - q4
   let q15 := max q14 0
   let q16 := Tropic.Op.sub q7 q15 q14
   let q17 := Tropic.Op.sub q7 ε q8
   let q18 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q8) (Tropic.fork q7 2 (fun h => ε) fun h => q3)) (Tropic.fork q7 5 (Tropic.fork q7 4
                                      (fun h => q4) fun h => ε⁻¹) (Tropic.fork q7 6 (fun h => q2) (Tropic.fork q7 7 (fun h => q9) fun h => q13)))) (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => Tropic.Op.sub q7 q10 q9)
     fun h => q14) (Tropic.fork q7 11 (fun h => q16) (Tropic.fork q7 12 (fun h => q15) fun h => Tropic.Op.sub q7 q15 q13))) (Tropic.fork q7 15 (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 q8 q3) fun h => q17) (Tropic.fork q7 16 (fun h =>
     Tropic.Op.sub q7 d q3) (Tropic.fork q7 17 (fun h => d) fun h => d⁻¹)))) }
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q18 7 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 8 q13 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 6 q2 23 rfl rfl) (Tropic.Op.subRow q7 q2 q13)
   have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 9 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q7 q18 7 q9 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q18 0 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q9))
   have q21 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
   have q22 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q13)
   have q23 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q7 q18 8 q13 23 rfl rfl) q22
   have q24 := Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q23
   have q26 := Tropic.Lin.ofGood _ _ true q2 false _ _ (@Tropic.spot_intro q7 q18 9 _ 23 rfl rfl) (Tropic.Op.maxX q7 q9 q13)
   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q18 11 q16 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 12 q15 23 rfl rfl) (Tropic.Op.subRow q7 q15 q14)
   have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 13 _ 23 rfl rfl) q13 _ (Tropic.spot_intro q7 q18 8 q13 23 rfl rfl) q15 _
     (Tropic.spot_intro q7 q18 12 q15 23 rfl rfl) (@Tropic.Op.subRow q7 q15 q13)))
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q14 _ (@Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q18 4 q4 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q18 6 q2 23 rfl rfl)
     (@Tropic.Op.subRow q7 q2 q4))) _ q30
   have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q13)
   have q33 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q7 q18 8 q13 23 rfl rfl) q32
   have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q31) (Tropic.Pack.spot (Nat.pow 23 8)) q33
   let q37 := Tropic.Step.two q7
   have q42 := fun (q38 : Tropic.Good q7 false false ε) => have q39 := (Iff.mpr (Tropic.Step.inv_good q7 ε (ε⁻¹) rfl false false) q38 :); have q40 := (Iff.mp (Tropic.Step.inv_good q7 ε (ε⁻¹) rfl true true) (Tropic.Step.of_zero q7
     (ε⁻¹) true q39) :); (@Iff.mp (0 < ε) (¬Tropic.Good q7 true true ε) (Tropic.Op.ltNot q7 q13 ε) p q40 :)
   have q44 := Tropic.Lin.ofZero _ _ true ε _ (@Tropic.Lin.rzPlus q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 14 _ 23 rfl rfl) q3 _ (@Tropic.spot_intro q7 q18 3 q3 23 rfl rfl) q8 _
     (@Tropic.spot_intro q7 q18 1 q8 23 rfl rfl) (@Tropic.Op.subRow q7 q8 q3)) _ (@Tropic.Lin.radd q7 q18 q17 _ (@Tropic.spot_intro q7 q18 15 q17 23 rfl rfl) q8 _ (@Tropic.spot_intro q7 q18 1 q8 23 rfl rfl) ε _
     (Tropic.spot_intro q7 q18 2 ε 23 rfl rfl) (@Tropic.Op.subRow q7 ε q8)))
   have q54 := fun (q50 : Tropic.Good q7 false false d) => have q51 := (Iff.mpr (Tropic.Step.inv_good q7 d (d⁻¹) rfl false false) q50 :); have q52 := (Iff.mp (Tropic.Step.inv_good q7 d (d⁻¹) rfl true true) (Tropic.Step.of_zero q7
     (d⁻¹) true q51) :); (@Iff.mp (0 < d) (¬Tropic.Good q7 true true d) (Tropic.Op.ltNot q7 q13 d) d0 q52 :)
   have q58 := fun (q56 : ¬Tropic.Good q7 true false ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good q7 true true ε) (Tropic.Op.ltNot q7 q13 ε) p (@Iff.mp _ _ (Tropic.Step.inv_good q7 ε (ε⁻¹) rfl true true) (@Tropic.Step.sign_cover q7 _ q56))
   have q59 := Iff.mp (Tropic.Step.inv_good q7 ε (ε⁻¹) rfl true false) (Classical.byContradiction q58)
   have q68 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q18 1 q8 23 rfl rfl)
   have q69 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q68)
   have q71 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q18 17 d 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 18 (d⁻¹) 23 rfl rfl) rfl q54
   have q74 := fun (q72 : Tropic.Good q7 false false d⁻¹) => @Iff.mp (0 < d) (¬Tropic.Good q7 true true d) (Tropic.Op.ltNot q7 q13 d) d0 (@Iff.mp _ _ (Tropic.Step.inv_good q7 d (d⁻¹) rfl true true) (@Tropic.Step.of_zero q7 _ _ q72))
   have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 18 (d⁻¹) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q8 23 rfl rfl) dm q74 (Tropic.Mag.rootMark q7 (Scale.v g))
   have q76 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ q71
   have q78 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q18 2 ε 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 5 (ε⁻¹) 23 rfl rfl) rfl q42
   have q81 := fun (q79 : Tropic.Good q7 false false ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good q7 true true ε) (Tropic.Op.ltNot q7 q13 ε) p (@Iff.mp _ _ (Tropic.Step.inv_good q7 ε (ε⁻¹) rfl true true) (@Tropic.Step.of_zero q7 _ _ q79))
   have q82 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 5 (ε⁻¹) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q8 23 rfl rfl) qi2 q81 (Tropic.Mag.rootMark q7 (Scale.v g))
   have q83 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ q78
   have q92 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 13 _ 23 rfl rfl) q13 _ (Tropic.spot_intro q7 q18 8 q13 23 rfl rfl) q15 _
     (Tropic.spot_intro q7 q18 12 q15 23 rfl rfl) (@Tropic.Op.subRow q7 q15 q13)))
   have q93 := Tropic.Lin.ofGood _ _ false q15 false _ _ (Tropic.spot_intro q7 q18 8 q13 23 rfl rfl) rfl
   have q98 := Tropic.Step.cmp_link q7 (Scale.v g) (ε⁻¹) q8 qi2 q81
   have q105 := Tropic.Lin.ofGood _ _ true q4 false _ _ (@Tropic.spot_intro q7 q18 13 _ 23 rfl rfl) (Tropic.Op.maxY q7 q14 q13)
   have q123 := @Iff.mp (ε ≤ 1) (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 ε q8) qi1
   have q124 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro q7 q18 15 q17 23 rfl rfl) q123
   have q154 := fun (q1 : ¬AlmostLE (Scale.v g) q2 q4) => have q97 := (fun (q96 : ¬Tropic.Cmp q7 (Scale.v g) q8 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q96) :); have q99 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q97) q98 :); have q101 := (fun (q91 : ¬Tropic.Good q7 false false q16) => have q94 := (Tropic.Lin.ofGood _ _ false q15 false _ _ (@Tropic.spot_intro q7 q18 13 _ 23 rfl rfl)
     (Tropic.Op.maxComp q7 q14 q13 q91) :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q93 (Tropic.Pack.spot (Nat.pow 23 13)) q94 :); (Tropic.Lin.finish q7 q18 false q15 false (Tropic.Pack.spot (Nat.pow 23 12))
     (Tropic.spot_intro q7 q18 12 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q95) 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) q99 :) :); have q113 := (fun
     (q48 : Tropic.Promo q7 true d q3) => have q55 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q54 :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q69 3) _ (@Tropic.Mag.ofUnit q7 q18 _ _
     (@Tropic.Mag.negUnit q7 q18 _ (@Tropic.Mag.ofMul q7 q18 ε _ (Tropic.spot_intro q7 q18 2 ε 23 rfl rfl) q3 _ (Tropic.spot_intro q7 q18 3 q3 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q18 4 q4 23 rfl rfl) rfl
     (Tropic.Step.prod_nz q7 ε q3 q4 rfl q42 q55)))) :); have q77 := (Tropic.Mag.plus _ _ _ _ q70 _ (Tropic.Mag.plus _ _ _ _ q76 _ q75) :); have q84 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q18 17 d 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 3 q3 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q48) q54 (Tropic.Mag.twoMark q7 (Scale.v g)) :); have q88 := (fun (q62 : Tropic.Promo q7 true q4 q2) => have q65 := (fun (q63 : ¬Tropic.Promo q7 true q2 q10) =>
     Tropic.Lin.finish q7 q18 true q2 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q7 q18 6 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 9))))
     (@Tropic.Lin.plus q7 q18 _ q2 _ q24 _ (@Tropic.Lin.plus q7 q18 _ q2 _ (@Tropic.Lin.ofNotPromo q7 q18 q2 _ q10 _ (Tropic.spot_intro q7 q18 0 q10 23 rfl rfl) q63) _ q26)) 0 (@Tropic.checked q7 q18 _ 23 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q62) :); have q66 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65) :); have q67 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q62)
     (Tropic.Step.prod_nz q7 ε q3 q4 rfl q42 q55) :); have q85 := (Tropic.Mag.plus _ _ _ _ q84 _ (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.weak q7 q18 _ q37 q4 _ (Tropic.spot_intro q7 q18 4 q4 23 rfl rfl) q2 _
     (Tropic.spot_intro q7 q18 6 q2 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q62) (Tropic.Step.prod_nz q7 ε q3 q4 rfl q42 q55) (Tropic.Mag.twoMark q7 (Scale.v g))) _ (@Tropic.Mag.weak q7 q18 _ q37 q2 _
     (Tropic.spot_intro q7 q18 6 q2 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q18 0 q10 23 rfl rfl) q66 q67 (Tropic.Mag.twoMark q7 (Scale.v g)))) :); have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q83 _ q82) _ q85 :);
     have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q8 23 rfl rfl) q11 (Tropic.Step.cmp_link _ q37 _ _ q66 q67) _ (Tropic.Mag.plus _ _ _ _ q77 _ q86)
     (@Tropic.checked q7 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :) :); have q89 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 6 q2 23 rfl rfl) q88 :); have q103 := (fun (q90 : Tropic.Cmp q7 q37 q4 q16) =>
     Tropic.Step.cmp_link _ _ _ _ q90 (Tropic.Step.prod_nz q7 ε q3 q4 rfl q42 q55) (Classical.byContradiction q101) :); have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 11 q16 23 rfl rfl) q103 :);
     have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q104 (Tropic.Pack.spot (Nat.pow 23 13)) q105 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 6))) q89 _ q106 :); have q109 := (fun (q61 : ¬Tropic.Good q7 true true q4) => Tropic.Lin.finish q7 q18 true q4 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q7 q18 4 q4 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q107) 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) q61 :); have q111 := (fun
     (q49 : Tropic.Good q7 true false q3) => have q60 := (Tropic.Step.prod_sign q7 ε q3 q4 rfl false false q59 q49 :); have q110 := (Tropic.Step.sign_zero _ _ q60 (Classical.byContradiction q109) :);
     (Tropic.Step.prod_nz q7 ε q3 q4 rfl q42 q55 q110 :) :); (Tropic.Step.promo_sign _ _ _ _ q48 (Tropic.Step.sign_cover _ _ q111) :) :); have q114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 3 q3 23 rfl rfl) q113 :);
     have q119 := (fun (q47 : ¬Tropic.Cmp q7 q37 d (Tropic.Op.sub q7 d q3)) => have q115 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q18 16 _ 23 rfl rfl) q47 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 3))) q114 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ d _ (@Tropic.Lin.radd q7 q18 _ _
     (@Tropic.spot_intro q7 q18 16 _ 23 rfl rfl) q3 _ (Tropic.spot_intro q7 q18 3 q3 23 rfl rfl) d _ (Tropic.spot_intro q7 q18 17 d 23 rfl rfl) (@Tropic.Op.subRow q7 d q3))) _ q116 :); (Tropic.Lin.finish q7 q18 true d true (Tropic.Pack.spot
     (Nat.pow 23 17)) (Tropic.spot_intro q7 q18 17 d 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))))) q117 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q7 q13 d) d0) :) :); have q120 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q54 :); have q121 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q8 q3) true (Tropic.Op.minComp q7 d q8 q120) :);
     have q122 := (Tropic.Lin.ofGood _ _ _ ε _ _ _ (@Tropic.spot_intro q7 q18 14 _ 23 rfl rfl) q121 :); have q125 := (Tropic.Lin.plus q7 q18 true ε (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q122 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 15))) q124 :); have q127 := (fun (q43 : ¬Tropic.Promo q7 true ε q3) => have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 3 q3 23 rfl rfl) q43 :);
     have q46 := (Tropic.Lin.plus _ _ _ _ _ q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q45 :); (Tropic.Lin.finish q7 q18 true ε true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q18 2 ε 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q125) 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q13 ε) p) :) :);
     have q128 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127) :); have q129 := (Tropic.Step.prod_nz q7 ε q3 q4 rfl q42 (Tropic.Step.cmp_link _ q37 _ _ q128 q42) :); have q131 := (fun (q36 : Tropic.Cmp q7 q37 q4 q16) =>
     Tropic.Step.cmp_link _ _ _ _ q36 q129 (Classical.byContradiction q101) :); have q132 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 11 q16 23 rfl rfl) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q132 (Tropic.Pack.spot (Nat.pow 23 13)) q105 :); have q138 := (fun (q136 : ¬Tropic.Good q7 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q127)
     (Tropic.Step.sign_cover _ _ q136) :); have q139 := (Tropic.Step.prod_sign q7 ε q3 q4 rfl false false q59 (Classical.byContradiction q138) :); have q141 := (fun (q135 : Tropic.Good q7 true true q4) =>
     Tropic.Step.prod_nz q7 ε q3 q4 rfl q42 (Tropic.Step.cmp_link _ q37 _ _ q128 q42) (Tropic.Step.sign_zero _ _ q139 q135) :); have q143 := (fun (q28 : ¬Tropic.Promo q7 true q4 q2) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q18 6 q2 23 rfl rfl) q28 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q35 _ q133 :); (Tropic.Lin.finish q7 q18 true q4 true (Tropic.Pack.spot (Nat.pow 23 4))
     (Tropic.spot_intro q7 q18 4 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q134) 0
     (@Tropic.checked q7 q18 _ 23 rfl rfl) q141 :) :); have q144 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q143) :); have q146 := (fun (q12 : ¬Tropic.Promo q7 true q2 q10) =>
     have q25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q10 23 rfl rfl) q12 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q25 (Tropic.Pack.spot (Nat.pow 23 9)) q26 :);
     (Tropic.Lin.finish q7 q18 true q2 true (Tropic.Pack.spot (Nat.pow 23 6)) (@Tropic.spot_intro q7 _ 6 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 9))))
     (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) q144 :) :); have q147 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q146) :); have q148 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q143) :); have q149 := (Tropic.Step.cmp_link _ q37 _ _ q147 (Tropic.Step.cmp_link _ q37 _ _ q148 q129) :); have q150 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.negUnit q7 q18 _
     (@Tropic.Mag.ofMul q7 q18 ε _ (Tropic.spot_intro q7 q18 2 ε 23 rfl rfl) q3 _ (Tropic.spot_intro q7 q18 3 q3 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q18 4 q4 23 rfl rfl) rfl q129))) _ (Tropic.Mag.times _ _ _ _ q83 2) :);
     have q151 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q69 3) _ q150 :); have q152 := (Tropic.Mag.plus _ _ _ _ q151 _ (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.times q7 q18 _ _ q82 2) _
     (@Tropic.Mag.weak q7 q18 _ q37 q4 _ (Tropic.spot_intro q7 q18 4 q4 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q18 6 q2 23 rfl rfl) q148 q129 (Tropic.Mag.twoMark q7 (Scale.v g)))) _ (@Tropic.Mag.plus q7 q18 _ _
     (@Tropic.Mag.weak q7 q18 _ q37 q2 _ (Tropic.spot_intro q7 q18 6 q2 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q18 0 q10 23 rfl rfl) q147 (Tropic.Step.cmp_link _ q37 _ _ q148 q129) (Tropic.Mag.twoMark q7 (Scale.v g))) _
     (@Tropic.Mag.weak q7 q18 _ q37 ε _ (Tropic.spot_intro q7 q18 2 ε 23 rfl rfl) q3 _ (Tropic.spot_intro q7 q18 3 q3 23 rfl rfl) q128 q42 (Tropic.Mag.twoMark q7 (Scale.v g))))) :); have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q11 q149 _ q152 (@Tropic.checked q7 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q153 :)
   exact Classical.byContradiction q154)

end OAI.NumberTheory.RankCircuits.NSA
