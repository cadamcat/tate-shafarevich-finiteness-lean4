-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Geom

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die Finset

variable {I J : Type} [Fintype I] [Fintype J] {A : I → ℝ} {f : (I → ℕ) → ℝ}
variable {x : J → I} {y : I}

/-- Scalar service: if y has enough resource to serve all x-demand,
assume payoff at least total demand. Lower bound expectation:
sum over shipped states (injectively raise y by demand), use
Bernoulli inequality for weight factor and second moment. -/
theorem single (h : ∀ i, 0 ≤ A i) (inj : Function.Injective x) (ne : ∀ j, x j ≠ y)
    (pay : ∀ z : I → ℕ, (∑ j, z (x j)) ≤ z y → (∑ j, (z (x j):ℝ)) ≤ f z)
    (nn : ∀ z, 0 ≤ f z)
    {a : ℝ} (hf : (iid A).Mean f a) :
    let M := ∑ j, A (x j)
    M * (1 - (2*M+1)/(A y+1)) ≤ a := by
  intro M
  let n (z : I → ℕ) := ∑ j, z (x j)
  let ship (z : I → ℕ) (i : I) := z i + if i=y then n z else 0
  have ship_n z : n (ship z) = n z := by simp [n,ship,ne]
  have hi : Function.Injective ship := by
    intro z w e
    have g := congrArg n e
    simp only [ship_n] at g
    funext i
    exact Nat.add_right_cancel (show z i + (if i=y then n z else 0) = _
      from by rw [g]; simpa [ship,g] using congrFun e i)
  have hy := h y
  have wage (z) : (iid A).w z * ((n z:ℝ) - (A y+1)⁻¹ * (n z:ℝ)^2)
      ≤ (iid A).w (ship z) * f (ship z) := by
    have py : (n z:ℝ) ≤ f (ship z) := by
      rw [←ship_n z]
      unfold n; rw [Nat.cast_sum]
      apply pay
      change n (ship z) ≤ _
      rw [ship_n]
      simp [ship]
    rw [show (iid A).w (ship z) = (iid A).w z * ratio (A y)^n z by
      simp only [iid,Die.pi,geom,Function.comp_apply,ship,pow_add,←mul_assoc]
      rw [prod_mul_distrib]
      simp [apply_ite]]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (?_ : _ ≤ _) ((iid A).nn z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left py (pow_nonneg (ratio_nonneg _) _))
    rw [show ratio (A y) = 1 + -(A y+1)⁻¹ by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := A y + 1
                                              let q3 := q2⁻¹
                                              let q4 := 1 + -q3
                                              let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              let q7 := max (A y) 0
                                              let q8 := q7 + 1
                                              let q9 := q8⁻¹
                                              let q10 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
                                              have q11 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q10)
                                              have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
                                              have q13 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q7) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q9) q12
                                              have q14 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q7 q8) q13
                                              let q15 := RankCircuits.Cash.Proof.pre q7 1 q10
                                              have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              let q17 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                              have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q19 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q18
                                              let q20 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                                              have q21 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q20
                                              have q22 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q19 q21
                                              let q23 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                                              let q24 := RankCircuits.Cash.Proof.node q23 q20
                                              have q25 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q24
                                              have q26 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q20 q23) q25
                                              have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q22 (RankCircuits.Cash.Proof.normNeg _ _ _ q14 q16) q26
                                              have q28 := fun (q5 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt (ratio (A y)) q4) => RankCircuits.Cash.Proof.certify _ _ _ _ q27 q5
                                              have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q32 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                                              let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                              have q34 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q20 (RankCircuits.Cash.Proof.leaf
                                                ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q33 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q30 q31 q32
                                              let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                                              let q36 := RankCircuits.Cash.Proof.node q35 q33
                                              have q37 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q36
                                              have q38 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q35 q33) q37
                                              have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q34) q38
                                              have q40 := fun (q29 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q4 (ratio (A y))) => RankCircuits.Cash.Proof.certify _ _ _ _ q39 q29
                                              have q43 := And.left (@RankCircuits.Cash.Rules.max_rule ℝ q6 (A y) 0)
                                              let q44 := RankCircuits.Cash.Proof.pre (A y) 1 RankCircuits.Cash.Proof.eps
                                              have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q46 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (A y)) q45
                                              have q47 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q7) q46 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              have q48 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q47 q43
                                              have q51 := fun (q49 : 0 < q9) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q9 _ _ _ _
                                                (@RankCircuits.Cash.Proof.normAtom ℝ q6 q9) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q32) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q49
                                              have q53 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q7) (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              let q54 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
                                              have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q56 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q30 q55 q32
                                              let q57 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                                              let q58 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q57
                                              have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q53 q56) (@RankCircuits.Cash.Proof.azl ℝ q6 q58)
                                              have q61 := fun (q52 : q8 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q59 q52
                                              have q62 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q8)
                                              have q64 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl
                                              have q65 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q32
                                              let q66 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                              have q67 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (A y)) q65 (@RankCircuits.Cash.Proof.azr ℝ q6 q66)
                                              have q68 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q67 hy
                                              have q69 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q66
                                              have q70 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q64 q68 q69
                                              have q71 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q70 q48 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q66 _ _ _ q45
                                                (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                              have q73 := fun (q63 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q58) => have q72 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q63 q71
                                                (@RankCircuits.Cash.Proof.both ℝ _ _ q57 _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) q32) :);
                                                (RankCircuits.Cash.Proof.hfalse q72 :)
                                              have q74 := Or.resolve_right (Or.imp q51 q61 (And.left (And.right q62))) q73
                                              have q75 := RankCircuits.Cash.Proof.preR q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q44)
                                              have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q75 (@Eq.refl Bool true)
                                              let q77 := RankCircuits.Cash.Proof.pre q9 1 q44
                                              let q78 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77
                                              have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q12 (@RankCircuits.Cash.Proof.aj ℝ q6 q78 q35)
                                              have q80 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q48 q74 q79
                                              have q83 := fun (q81 : q8 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q59 q81
                                              have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q10) rfl
                                              let q86 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                              have q87 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q85 q12 (@RankCircuits.Cash.Proof.aj ℝ q6 q86 q35)
                                              have q88 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q9) q87
                                              have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              let q90 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                              have q91 := @RankCircuits.Cash.Proof.both ℝ _ q86 q35 q90 q23 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q89 q16 q32
                                              have q92 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q88 q91) (@RankCircuits.Cash.Proof.right0 ℝ _ q90 q23 _ _ _
                                                (@RankCircuits.Cash.Proof.aj ℝ _ _ q90) (@RankCircuits.Cash.Proof.aj ℝ _ _ q23))
                                              have q94 := fun (q84 : q8 * q9 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q92 q84
                                              have q95 := Or.imp q83 q94 (And.right (And.right (And.right q62)))
                                              have q98 := fun (q96 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q58) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q58 _ _ q96 q71
                                                (@RankCircuits.Cash.Proof.both ℝ _ _ q57 _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) q32))
                                              have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q44) rfl
                                              have q100 := RankCircuits.Cash.Proof.preL q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q44)
                                              have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q100 (@Eq.refl Bool true)
                                              have q102 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q90 q66 q66 q78 (RankCircuits.Cash.Proof.node q66 q78) q99 q101
                                                (@RankCircuits.Cash.Proof.aj ℝ q6 q66 q78)
                                              have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q54) rfl
                                              have q104 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q10 RankCircuits.Cash.Proof.eps q10 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q10)
                                              have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q104 (@Eq.refl Bool true)
                                              have q106 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q90 q57 q57 q35 (RankCircuits.Cash.Proof.node q35 q57) q103 q105
                                                (@RankCircuits.Cash.Proof.ajs ℝ q6 q57 q35)
                                              have q107 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q102 q106 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                              have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q7 _ _ _ 1 q100) rfl
                                              have q109 := RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q10)
                                              have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q109 rfl
                                              let q111 := RankCircuits.Cash.Proof.pre q7 1 q77
                                              let q112 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q111
                                              let q113 := RankCircuits.Cash.Proof.pre q7 2 q10
                                              let q114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q113
                                              have q115 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q108 q110 (@RankCircuits.Cash.Proof.ajs ℝ q6 q112 q114)
                                              let q116 := RankCircuits.Cash.Proof.node q114 q66
                                              have q117 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q66 q114) (@RankCircuits.Cash.Proof.aj ℝ q6 q116 q78)
                                              let q118 := RankCircuits.Cash.Proof.node q112 q35
                                              have q119 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q35 q112) (@RankCircuits.Cash.Proof.aj ℝ q6 q118 q57)
                                              have q120 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q116 q78) (RankCircuits.Cash.Proof.node q118 q57)
                                              have q121 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q117 q119 q120
                                              have q122 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q115 q121
                                              have q123 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q95 q98) q122
                                              have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q77) (@Eq.refl Bool true)
                                              have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q113) (@Eq.refl Bool true)
                                              have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q44) rfl
                                              let q127 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q113
                                              let q128 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                                              have q129 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q125 q126 (@RankCircuits.Cash.Proof.aj ℝ q6 q127 q128)
                                              let q130 := RankCircuits.Cash.Proof.node q127 q128
                                              let q131 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                                              have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q129 q124 (@RankCircuits.Cash.Proof.aj ℝ q6 q130 q131)
                                              have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q54) rfl
                                              have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q111) (@Eq.refl Bool true)
                                              have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q15) rfl
                                              let q136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111
                                              have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@RankCircuits.Cash.Proof.aj ℝ q6 q136 q23)
                                              let q138 := RankCircuits.Cash.Proof.node q136 q23
                                              let q139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                                              have q140 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q137 q133 (@RankCircuits.Cash.Proof.aj ℝ q6 q138 q139)
                                              have q141 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q132 q140 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                              have q142 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                                              have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q142 rfl
                                              have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q10) rfl
                                              have q145 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q90
                                              have q146 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q90 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q90 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q90) q143 q144 q145
                                              have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q54) rfl
                                              have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q104 rfl
                                              have q149 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q90 q139 q139 q23 (RankCircuits.Cash.Proof.node q23 q139) q147 q148
                                                (@RankCircuits.Cash.Proof.ajs ℝ q6 q139 q23)
                                              have q150 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q90) (RankCircuits.Cash.Proof.node q23 q139)
                                              have q151 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q146 q149 q150
                                              have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q15) rfl
                                              have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q109 rfl
                                              have q154 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q139 q23 q23 q127 (RankCircuits.Cash.Proof.node q127 q23) q152 q153
                                                (@RankCircuits.Cash.Proof.ajs ℝ q6 q23 q127)
                                              have q155 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q127
                                              let q156 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q127
                                              have q157 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q155 (@RankCircuits.Cash.Proof.aj ℝ q6 q156 q90)
                                              have q158 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                              let q159 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q15
                                              have q160 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q158 (@RankCircuits.Cash.Proof.aj ℝ q6 q159 q139)
                                              have q161 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q156 q90) (RankCircuits.Cash.Proof.node q159 q139)
                                              have q162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q157 q160 q161
                                              have q163 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q151 q154 q162
                                              have q164 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q95 q98) q163
                                              have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q10) rfl
                                              have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q142 rfl
                                              have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q113) rfl
                                              have q168 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q114
                                              let q169 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q114
                                              have q170 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q127 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q114 q169 q166 q167 q168
                                              have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q165 (@RankCircuits.Cash.Proof.aj ℝ q6 q169 q86)
                                              have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q15) rfl
                                              have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q54) rfl
                                              have q174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q172 q173 (@RankCircuits.Cash.Proof.aj ℝ _ _ q57)
                                              have q175 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q169 q86) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q15) q57)
                                              have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q171 q174 q175
                                              have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q178 := @RankCircuits.Cash.Proof.left0 ℝ _ q127 q128 q114 RankCircuits.Cash.Proof.z q128 q177 (@RankCircuits.Cash.Proof.azl ℝ q6 q128)
                                              have q179 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q128
                                              let q180 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q128
                                              have q181 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q114 q130 q128 q180 q178 q179
                                              let q182 := RankCircuits.Cash.Proof.node q131 q86
                                              have q183 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q181 (@RankCircuits.Cash.Proof.aj ℝ q6 q131 q86) (@RankCircuits.Cash.Proof.aj ℝ q6 q180 q182)
                                              have q184 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                              let q185 := RankCircuits.Cash.Proof.node q136 q35
                                              have q186 := @RankCircuits.Cash.Proof.left1 ℝ _ q136 q23 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q15) q35 q185 q184 (@RankCircuits.Cash.Proof.aj ℝ q6 q136 q35)
                                              have q187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q186 q55 (@RankCircuits.Cash.Proof.azr ℝ q6 q185)
                                              have q188 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q180 q182) q185
                                              have q189 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q183 q187 q188
                                              have q190 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q123 q141) (RankCircuits.Cash.Proof.heqMul _ _ _ q164 q176) q189
                                              have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q17) (@Eq.refl Bool true)
                                              have q192 := RankCircuits.Cash.Proof.preL (A y) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q17)
                                              have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q192 (@Eq.refl Bool true)
                                              let q194 := RankCircuits.Cash.Proof.pre (A y) 1 q17
                                              let q195 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q194
                                              have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q191 q193 (@RankCircuits.Cash.Proof.ajs ℝ q6 q20 q195)
                                              have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q15) rfl
                                              have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q7 _ _ _ 1 q75) rfl
                                              let q199 := RankCircuits.Cash.Proof.node q112 q23
                                              have q200 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q66 q23 q23 q112 q199 q197 q198 (@RankCircuits.Cash.Proof.ajs ℝ q6 q23 q112)
                                              let q201 := RankCircuits.Cash.Proof.node q195 q20
                                              have q202 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q200 q196 (@RankCircuits.Cash.Proof.aj ℝ q6 q199 q201)
                                              have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q44) rfl
                                              have q204 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q143 q203 q69
                                              have q205 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q66) (RankCircuits.Cash.Proof.node q199 q201)
                                              have q206 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q204 q202 q205
                                              have q208 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q209 := @RankCircuits.Cash.Proof.both ℝ _ q136 q35 q112 q23 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q208 q16 q32
                                              have q210 := @RankCircuits.Cash.Proof.right0 ℝ _ q199 q201 q185 RankCircuits.Cash.Proof.z q201 q209 (@RankCircuits.Cash.Proof.azl ℝ q6 q201)
                                              have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q213 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q211 q212 q32
                                              have q214 := @RankCircuits.Cash.Proof.left0 ℝ _ q180 q182 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q66) RankCircuits.Cash.Proof.z q182 q213 (@RankCircuits.Cash.Proof.azl ℝ q6 q182)
                                              have q215 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q214 q210 (@RankCircuits.Cash.Proof.aj ℝ q6 q182 q201)
                                              have q218 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) (@RankCircuits.Cash.Proof.normNeg ℝ _ q2 _ q180 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ q66 _ _
                                                (@RankCircuits.Cash.Proof.normAtom ℝ q6 (A y)) (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.ajs ℝ _ q66 _))
                                                (@RankCircuits.Cash.Proof.both ℝ _ _ q66 _ q128 _ _ _ q30 q45 q32)) (@RankCircuits.Cash.Proof.azl ℝ q6 q180)
                                              have q220 := fun (q217 : q2 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q218 q217
                                              have q222 := @RankCircuits.Cash.Proof.ajs ℝ q6 q66 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                              have q223 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (A y)) (@RankCircuits.Cash.Proof.normOne ℝ q6) q222
                                              have q224 := RankCircuits.Cash.Proof.invOther _ _ _ _ q223 q223 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3)
                                              have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q17) rfl
                                              have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q192 rfl
                                              let q227 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q194
                                              have q228 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q225 q226 (@RankCircuits.Cash.Proof.ajs ℝ q6 q33 q227)
                                              have q229 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q223 q224 q228
                                              have q230 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q194 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q231 := @RankCircuits.Cash.Proof.both ℝ _ q227 q33 q195 q20 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q230 q18 q32
                                              let q232 := RankCircuits.Cash.Proof.node q227 q33
                                              have q233 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q2 * q2⁻¹) q232 q201 q229 q231
                                              have q234 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q201
                                              have q235 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q233 q234
                                              have q237 := fun (q221 : q2 * q2⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q235 q221
                                              have q238 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q2)
                                              have q239 := Or.imp q220 q237 (And.right (And.right (And.right q238)))
                                              have q242 := fun (q240 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q180) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q180 _ _ q240 q70 q213)
                                              have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q194) (@Eq.refl Bool true)
                                              have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q17) (@Eq.refl Bool true)
                                              have q245 := @RankCircuits.Cash.Proof.mulL ℝ _ q195 q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q227 q33 q232 q243 q244 (@RankCircuits.Cash.Proof.aj ℝ q6 q227 q33)
                                              have q246 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q232
                                              have q247 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q201 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q232 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q232) q166 q245 q246
                                              have q248 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q239 q242) q247
                                              have q249 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (Or.resolve_left q95 q98) q248 (@RankCircuits.Cash.Proof.both ℝ _ _ q23 _ q232 q90 _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ q90 _ _ q90 q30
                                                (@RankCircuits.Cash.Proof.azl ℝ _ q90)) (@RankCircuits.Cash.Proof.aj ℝ _ q23 q232) (@RankCircuits.Cash.Proof.aj ℝ _ q90 _))
                                              have q250 := @RankCircuits.Cash.Proof.left1 ℝ _ q131 q86 q90 RankCircuits.Cash.Proof.z q131 q89 (@RankCircuits.Cash.Proof.azr ℝ q6 q131)
                                              have q251 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q194 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q252 := @RankCircuits.Cash.Proof.both ℝ _ q195 q20 q227 q33 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q251 q31 q32
                                              have q253 := @RankCircuits.Cash.Proof.right1 ℝ _ q23 q232 q201 RankCircuits.Cash.Proof.z q23 q252 (@RankCircuits.Cash.Proof.azr ℝ q6 q23)
                                              have q254 := @RankCircuits.Cash.Proof.both ℝ _ q182 q201 q90 (RankCircuits.Cash.Proof.node q23 q232) q131 q23 (RankCircuits.Cash.Proof.node q131 q23) q250 q253
                                                (@RankCircuits.Cash.Proof.aj ℝ q6 q131 q23)
                                              have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q257 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q256 q16 q32
                                              have q259 := fun (q42 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q24)) =>
                                                have q207 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q70 q42 q206 :);
                                                have q216 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q190 q207 q215 :);
                                                have q255 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q216 q249 q254 :);
                                                have q258 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q80 q255 q257 :); (RankCircuits.Cash.Proof.hfalse q258 :)
                                              have q263 := fun (q261 : max (A y) 0 = A y) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q7 q66 q57 _
                                                (@RankCircuits.Cash.Proof.normAtom ℝ q6 (A y)) (@RankCircuits.Cash.Proof.normNeg ℝ _ q7 q139 q57 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q7) q55)
                                                (@RankCircuits.Cash.Proof.aj ℝ _ q66 q57)) q261
                                              have q265 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q7) q55
                                              have q266 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q265 (@RankCircuits.Cash.Proof.azl ℝ q6 q57)
                                              have q268 := fun (q264 : max (A y) 0 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q266 q264
                                              have q269 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ q6 (A y) 0)
                                              have q271 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q166 q126 q179
                                              have q272 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.mulR ℝ _ q35 q33 _ q185 q232 _ (@RankCircuits.Cash.Proof.mulL ℝ _ _ q66 q35 q35 q136 q185
                                                (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ q15 q15 _ _ _ (@RankCircuits.Cash.Proof.epsL ℝ q6 q15) (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ q44 q15 q111 _ _ _
                                                (RankCircuits.Cash.Proof.preR q7 _ _ _ 1 q75) (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.ajs ℝ _ q35 q136)) q228 (@RankCircuits.Cash.Proof.aj ℝ _ q185 q232))
                                                (@RankCircuits.Cash.Proof.aj ℝ _ q180 _)
                                              have q274 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q128 (RankCircuits.Cash.Proof.leaf
                                                ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q127 RankCircuits.Cash.Proof.z q130 q130 q211 (@RankCircuits.Cash.Proof.ajs ℝ q6 q128 q127) (@RankCircuits.Cash.Proof.azl ℝ q6 q130)
                                              have q275 := @RankCircuits.Cash.Proof.right0 ℝ _ q156 q90 q180 q130 (RankCircuits.Cash.Proof.node q130 q90) q274 (@RankCircuits.Cash.Proof.aj ℝ q6 q130 q90)
                                              have q276 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q277 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q276 (@RankCircuits.Cash.Proof.aj ℝ q6 q136 q23)
                                              let q278 := RankCircuits.Cash.Proof.node q139 q33
                                              have q279 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q33 q139) (@RankCircuits.Cash.Proof.aj ℝ q6 q227 q278)
                                              let q280 := RankCircuits.Cash.Proof.node q227 q278
                                              have q281 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q277 q279 (@RankCircuits.Cash.Proof.aj ℝ q6 q138 q280)
                                              have q282 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q130 q90) (RankCircuits.Cash.Proof.node q138 q280)
                                              have q283 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q275 q281 q282
                                              have q285 := RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q10)
                                              have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 rfl
                                              have q287 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q17)
                                              have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 rfl
                                              let q289 := RankCircuits.Cash.Proof.pre q7 1 q17
                                              let q290 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289
                                              have q291 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q286 q288 (@RankCircuits.Cash.Proof.aj ℝ q6 q114 q290)
                                              have q292 := @RankCircuits.Cash.Proof.ajs ℝ q6 q57 (RankCircuits.Cash.Proof.node q114 q290)
                                              have q293 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q173 q291 q292
                                              have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q44) rfl
                                              have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q7 _ _ _ 1 q75) rfl
                                              have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q192 rfl
                                              have q297 := @RankCircuits.Cash.Proof.mulR ℝ _ q35 q33 q128 q112 q195 (RankCircuits.Cash.Proof.node q112 q195) q295 q296 (@RankCircuits.Cash.Proof.aj ℝ q6 q112 q195)
                                              have q298 := @RankCircuits.Cash.Proof.aj ℝ q6 q66 (RankCircuits.Cash.Proof.node q112 q195)
                                              have q299 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q294 q297 q298
                                              have q300 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q114 q290 q66 q116 _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q66 q114)
                                                (@RankCircuits.Cash.Proof.aj ℝ _ q116 q290)) (@RankCircuits.Cash.Proof.left1 ℝ _ q112 q195 q57 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q195 q57) (@RankCircuits.Cash.Proof.aj ℝ _ q112 _))
                                                (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                              have q301 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q299 q293 q300
                                              have q303 := @RankCircuits.Cash.Proof.left0 ℝ _ q136 q23 q112 RankCircuits.Cash.Proof.z q23 q208 (@RankCircuits.Cash.Proof.azl ℝ q6 q23)
                                              have q304 := @RankCircuits.Cash.Proof.left0 ℝ _ q139 q33 q57 RankCircuits.Cash.Proof.z q33 q55 (@RankCircuits.Cash.Proof.azl ℝ q6 q33)
                                              have q305 := @RankCircuits.Cash.Proof.both ℝ _ q227 q278 q195 q57 RankCircuits.Cash.Proof.z q33 q33 q230 q304 (@RankCircuits.Cash.Proof.azl ℝ q6 q33)
                                              have q306 := @RankCircuits.Cash.Proof.both ℝ _ q138 q280 q112 (RankCircuits.Cash.Proof.node q195 q57) q23 q33 (RankCircuits.Cash.Proof.node q23 q33) q303 q305
                                                (@RankCircuits.Cash.Proof.aj ℝ q6 q23 q33)
                                              have q307 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q177 q212 q32
                                              let q308 := RankCircuits.Cash.Proof.node q90 q290
                                              have q309 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q307 (@RankCircuits.Cash.Proof.aj ℝ q6 q90 q290) (@RankCircuits.Cash.Proof.azl ℝ q6 q308)
                                              have q310 := @RankCircuits.Cash.Proof.aj ℝ q6 q308 (RankCircuits.Cash.Proof.node q23 q33)
                                              have q311 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q309 q306 q310
                                              have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q15) rfl
                                              have q314 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ (@RankCircuits.Cash.Proof.mulL ℝ _ _ q90 _ _ q86 _ q166 q165 (@RankCircuits.Cash.Proof.aj ℝ _ _ q86)) q313
                                                (@RankCircuits.Cash.Proof.aj ℝ _ _ q35)
                                              have q315 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q95 q98) q314
                                              have q317 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q32
                                              have q318 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q224 q317 (@RankCircuits.Cash.Proof.azr ℝ q6 q33)
                                              have q320 := fun (q316 : 0 < q2⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q318 q316
                                              have q323 := fun (q321 : q2 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q218 q321
                                              have q326 := fun (q324 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q180) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q180 _ _ q324 q70 q213)
                                              have q327 := Or.resolve_right (Or.imp q320 q323 (And.left (And.right q238))) q326
                                              have q328 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q68 q327 q226
                                              have q329 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q328 (Or.resolve_left q239 q242) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q201 q227 q20 _
                                                (@RankCircuits.Cash.Proof.right0 ℝ _ q195 q20 q227 _ q20 q230 (@RankCircuits.Cash.Proof.azl ℝ _ q20)) q21)
                                              have q330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q44) rfl
                                              have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q192 rfl
                                              have q332 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q20 q128 q128 q227 (RankCircuits.Cash.Proof.node q128 q227) q330 q331
                                                (@RankCircuits.Cash.Proof.aj ℝ q6 q128 q227)
                                              have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q54) rfl
                                              have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q287 rfl
                                              let q335 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q289
                                              have q336 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q333 q334 (@RankCircuits.Cash.Proof.ajs ℝ q6 q139 q335)
                                              have q337 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q128 q335) (RankCircuits.Cash.Proof.node q227 q139)
                                              have q338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q128 q335) (@RankCircuits.Cash.Proof.aj ℝ q6 q227 q139) q337
                                              have q339 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q336 q338
                                              have q340 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q48 q329 q339
                                              have q341 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q340 (Or.resolve_left q239 q242) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q201 _ _ _
                                                (@RankCircuits.Cash.Proof.left0 ℝ _ q128 q335 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q128 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q335))
                                                (@RankCircuits.Cash.Proof.both ℝ _ q227 q139 q195 q20 _ _ _ q230 (@RankCircuits.Cash.Proof.aj ℝ _ q139 q20) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                              have q342 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q315 q341 (@RankCircuits.Cash.Proof.both ℝ _ _ q35 _ _ _ _ _
                                                (@RankCircuits.Cash.Proof.both ℝ _ _ q86 _ q335 q128 _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q128 _ _ q128 q211 (@RankCircuits.Cash.Proof.azl ℝ q6 q128))
                                                (@RankCircuits.Cash.Proof.aj ℝ _ q86 q335) (@RankCircuits.Cash.Proof.aj ℝ _ q128 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q35 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                              have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q344 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q289 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q345 := @RankCircuits.Cash.Proof.both ℝ _ q90 q290 q86 q335 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q343 q344 q32
                                              have q346 := @RankCircuits.Cash.Proof.right1 ℝ _ q128 (RankCircuits.Cash.Proof.node q86 q335) q308 RankCircuits.Cash.Proof.z q128 q345 (@RankCircuits.Cash.Proof.azr ℝ q6 q128)
                                              have q347 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q348 := @RankCircuits.Cash.Proof.right1 ℝ _ q139 q20 q33 RankCircuits.Cash.Proof.z q139 q18 (@RankCircuits.Cash.Proof.azr ℝ q6 q139)
                                              let q349 := RankCircuits.Cash.Proof.node q139 q20
                                              have q350 := @RankCircuits.Cash.Proof.both ℝ _ q23 q33 q35 q349 RankCircuits.Cash.Proof.z q139 q139 q347 q348 (@RankCircuits.Cash.Proof.azl ℝ q6 q139)
                                              have q351 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q346 q350 (@RankCircuits.Cash.Proof.aj ℝ q6 q128 q139)
                                              have q353 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q354 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q45 q353 q32
                                              have q358 := @RankCircuits.Cash.Proof.both ℝ _ q227 q139 q195 q20 RankCircuits.Cash.Proof.z q349 q349 q230 (@RankCircuits.Cash.Proof.aj ℝ q6 q139 q20) (@RankCircuits.Cash.Proof.azl ℝ q6 q349)
                                              have q359 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                              have q360 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q212 q359
                                              have q361 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q335
                                              have q362 := @RankCircuits.Cash.Proof.left0 ℝ _ q128 q335 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q66) (RankCircuits.Cash.Proof.leaf
                                                ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q335) q360 q361
                                              have q363 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q335) q349
                                              have q364 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q362 q358 q363
                                              have q365 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q340 (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ _ q66 _
                                                (Or.resolve_left q239 q242) q68 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q201 q66 _ _ q69 (@RankCircuits.Cash.Proof.aj ℝ _ _ q201))) q364
                                              have q366 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q315 q365 (@RankCircuits.Cash.Proof.both ℝ _ _ q35 _ q349 _ _ _
                                                (@RankCircuits.Cash.Proof.both ℝ _ _ q86 _ q335 _ _ _ q211 (@RankCircuits.Cash.Proof.aj ℝ _ q86 q335) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q35 q349)
                                                (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                              have q369 := fun (q260 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q36)) =>
                                                have q273 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q70 q260 q272 :);
                                                have q284 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q273 q164 q283 :); have q302 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q48 q260 q301 :);
                                                have q312 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q284 q302 q311 :);
                                                have q352 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q312 q342 q351 :); have q356 := (fun
                                                (q270 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q66 q57)) =>
                                                have q355 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q270 q352 q354 :); (RankCircuits.Cash.Proof.hfalse q355 :) :); have q357 := (Or.resolve_left
                                                (Or.imp q263 q268 (And.right q269)) q356 :); have q367 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q312 q366
                                                (@RankCircuits.Cash.Proof.both ℝ _ q308 _ _ _ _ q139 q139 q345 q350 (@RankCircuits.Cash.Proof.azl ℝ q6 q139)) :);
                                                have q368 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q357 q367 q353 :); (RankCircuits.Cash.Proof.hfalse q368 :)
                                              have q370 := fun (q1 : ¬ratio (A y) = q4) => have q41 := (Or.imp q28 q40 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); (Or.elim q41 q259 q369 :)
                                              exact Classical.byContradiction q370)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (one_add_mul_le_pow (show -2 ≤ -(A y+1)⁻¹ by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q3 := A y + 1
                                                    let q4 := q3⁻¹
                                                    let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have q6 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                                    have q7 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q6
                                                    let q8 := RankCircuits.Cash.Proof.pre (A y) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                    let q9 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q8
                                                    have q10 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (A y)) q7 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
                                                    have q11 := @RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.ge _ _ _ q10 hy
                                                    have q12 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                                                    have q13 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                                                    have q14 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                                    have q15 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q14 rfl
                                                    have q16 := @RankCircuits.Cash.Proof.hmul _ q5 _ _ _ _ _ q12 q13 q15
                                                    have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q20 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q18 q19 q6
                                                    have q21 := @RankCircuits.Cash.Proof.ajs ℝ q5 q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                    have q22 := @RankCircuits.Cash.Proof.normAdd _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (A y)) (@RankCircuits.Cash.Proof.normOne ℝ q5) q21
                                                    have q23 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ q22 q20
                                                    let q24 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q8
                                                    let q25 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q24
                                                    have q26 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q23 (@RankCircuits.Cash.Proof.azl ℝ q5 q25)
                                                    have q28 := fun (q17 : q3 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q26 q17
                                                    let q30 := RankCircuits.Cash.Proof.pre q4 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                    have q31 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q30) (@Eq.refl Bool true)
                                                    have q32 := @RankCircuits.Cash.Proof.preL _ q5 (A y) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q30)
                                                    have q33 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 (@Eq.refl Bool true)
                                                    let q34 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q30
                                                    let q35 := RankCircuits.Cash.Proof.pre (A y) (nat_lit 1) q30
                                                    have q36 := @RankCircuits.Cash.Proof.aj ℝ q5 q34 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
                                                    have q37 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q31 q33 q36
                                                    have q38 := @RankCircuits.Cash.Proof.invOther _ q5 _ _ _ q34 q22 q22 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4)
                                                    have q39 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ q22 q38 q37
                                                    have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    let q42 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q30
                                                    have q43 := @RankCircuits.Cash.Proof.both ℝ q5 q34 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q42 (RankCircuits.Cash.Proof.leaf
                                                      ⟨0, 1, 0⟩ q35) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q40 q41 q6
                                                    have q44 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ q39 q43
                                                    have q45 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q42
                                                    have q46 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q42) (RankCircuits.Cash.Proof.leaf
                                                      ⟨0, 1, 0⟩ q35)
                                                    have q47 := @RankCircuits.Cash.Proof.right0 _ q5 _ _ _ _ _ q45 q46
                                                    have q48 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q44 q47
                                                    have q50 := fun (q29 : q3 * q3⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q48 q29
                                                    have q51 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q3)
                                                    have q52 := Or.imp q28 q50 (And.right (And.right (And.right q51)))
                                                    have q55 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ q38 q40
                                                    have q56 := @RankCircuits.Cash.Proof.normSub ℝ q5 0 (q3⁻¹) RankCircuits.Cash.Proof.z q42 q42 (@RankCircuits.Cash.Proof.normZero ℝ q5) q55 (@RankCircuits.Cash.Proof.azl ℝ q5 q42)
                                                    have q58 := fun (q54 : q3⁻¹ ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q56 q54
                                                    have q61 := fun (q59 : 0 < q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ q22
                                                      (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q6) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q59
                                                    have q63 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                                                    have q64 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q14 rfl
                                                    have q65 := @RankCircuits.Cash.Proof.hmul _ q5 _ _ _ _ _ q12 q63 q64
                                                    have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                    have q67 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q66
                                                    have q68 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) q40
                                                    have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q70 := @RankCircuits.Cash.Proof.normNeg ℝ q5 (-q4) q42 q34 q68 q69
                                                    have q71 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q34
                                                    have q72 := @RankCircuits.Cash.Proof.normSub ℝ q5 (-2) (-q4) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q34 (RankCircuits.Cash.Proof.node
                                                      (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q34) q67 q70 q71
                                                    have q74 := @RankCircuits.Cash.Proof.right0 ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q34 (RankCircuits.Cash.Proof.leaf
                                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q34 q66 (@RankCircuits.Cash.Proof.azl ℝ q5 q34)
                                                    have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q81 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q79 q80 q6
                                                    have q84 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q35) (@Eq.refl Bool true)
                                                    have q85 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q30) (@Eq.refl Bool true)
                                                    let q86 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q30
                                                    have q87 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q86
                                                    have q88 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q15 q85 q87
                                                    have q89 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q86) (RankCircuits.Cash.Proof.leaf
                                                      ⟨0, 1, 1⟩ q35)
                                                    have q90 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q88 q84 q89
                                                    have q92 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                                                    have q93 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q30) rfl
                                                    let q94 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q30
                                                    have q95 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q94
                                                    have q96 := @RankCircuits.Cash.Proof.mulR _ q5 _ _ _ _ _ _ q92 q93 q95
                                                    have q97 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                    have q98 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q32 rfl
                                                    let q99 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q35
                                                    have q100 := @RankCircuits.Cash.Proof.mulR _ q5 _ _ _ _ _ _ q97 q98 (@RankCircuits.Cash.Proof.ajs ℝ q5 q24 q99)
                                                    have q101 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q94) (RankCircuits.Cash.Proof.node q99 q24)
                                                    have q102 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q96 q100 q101
                                                    have q103 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q14 rfl
                                                    have q104 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q30) rfl
                                                    have q105 := @RankCircuits.Cash.Proof.mulL ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q34 (RankCircuits.Cash.Proof.leaf
                                                      ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q94 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                      ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q94) q103 q104 q95
                                                    have q108 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                    have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q30 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                    have q110 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps)
                                                    have q111 := @RankCircuits.Cash.Proof.both ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q86 (RankCircuits.Cash.Proof.leaf
                                                      ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q94 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
                                                      ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q108 q109 q110
                                                    have q112 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q24
                                                    have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q35 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                    have q114 := @RankCircuits.Cash.Proof.right0 ℝ q5 q99 q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q35) RankCircuits.Cash.Proof.z q24 q113 (@RankCircuits.Cash.Proof.azl ℝ q5 q24)
                                                    have q115 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q111 q114 q112
                                                    have q117 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                    have q118 := @RankCircuits.Cash.Proof.right0 _ q5 _ _ _ _ _ q117 (@RankCircuits.Cash.Proof.azl ℝ q5 q24)
                                                    have q121 := fun (q1 : ¬-2 ≤ -q4) => have q73 := (@RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ q72 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                      have q75 := (@RankCircuits.Cash.Proof.hadd ℝ q5 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                      (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q34) q34 q65 q73 q74 :); have q77 := (fun
                                                      (q62 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q42) => have q76 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q62 q75 q69 :);
                                                      (RankCircuits.Cash.Proof.hfalse q76 :) :); have q78 := (Or.resolve_left (Or.imp q58 q61 (And.left q51)) q77 :); have q83 := (fun
                                                      (q53 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q25) => have q82 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q53 q78 q81 :);
                                                      (RankCircuits.Cash.Proof.hfalse q82 :) :); have q91 := (@RankCircuits.Cash.Proof.heqMul _ q5 _ _ _ (Or.resolve_left q52 q83) q90 :);
                                                      have q106 := (@RankCircuits.Cash.Proof.hmul _ q5 _ _ _ _ _ q73 q13 q105 :); have q107 := (@RankCircuits.Cash.Proof.hmul _ q5 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q78 q106 q102 :);
                                                      have q116 := (@RankCircuits.Cash.Proof.hadd _ q5 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q91 q107 q115 :);
                                                      have q119 := (@RankCircuits.Cash.Proof.hadd _ q5 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 q116 q118 :);
                                                      have q120 := (@RankCircuits.Cash.Proof.hadd _ q5 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q119 q19 :); (@RankCircuits.Cash.Proof.hfalse _ q5 q120 :)
                                                    exact Classical.byContradiction q121)) (n z)) (Nat.cast_nonneg (n z))]
  let V := ∑ j, A (x j)*(A (x j)+1)
  have m1 : (iid A).Mean (fun z => (n z:ℝ)) M := by simpa [M,n] using iid_first h x
  have m2 : (iid A).Mean (fun z => (n z:ℝ)^2) (V+M^2) := by
    convert! ((iid_second h inj).add (m1.scale (2*M))).sub (mean_const _ (M^2)) using 1
    · ext; simp only [n,M,Nat.cast_sum]; ring
    · unfold V; ring
  have vv : V ≤ M*(M+1) := by
    calc
      _ ≤ ∑ j, A (x j)*(M+1) := by
        apply sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_left
          (by gcongr; exact single_le_sum (fun _ _ => h _) hj) (h _)
      _ = _ := by rw [← sum_mul]
  refine le_trans (b := M - (A y+1)⁻¹ * (V+M^2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q3 := A y + 1
                                                      let q4 := q3⁻¹
                                                      let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                      let q6 := ∑ j, A (x j)
                                                      let q7 := RankCircuits.Cash.Proof.pre q6 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                      have q8 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q7) (@Eq.refl Bool true)
                                                      have q9 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                                      have q10 := @RankCircuits.Cash.Proof.preB _ q5 q6 _ _ _ 1 1 q9
                                                      have q11 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                      let q12 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q7
                                                      let q13 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre q6 (nat_lit 2) RankCircuits.Cash.Proof.eps)
                                                      have q14 := @RankCircuits.Cash.Proof.mulR _ q5 _ _ _ _ _ _ q8 q11 (@RankCircuits.Cash.Proof.ajs ℝ q5 q12 q13)
                                                      have q15 := @RankCircuits.Cash.Proof.ajs ℝ q5 q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                      have q16 := @RankCircuits.Cash.Proof.normAdd ℝ q5 q6 1 q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node
                                                        (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q12) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) (@RankCircuits.Cash.Proof.normOne ℝ q5) q15
                                                      have q17 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q16 q14
                                                      let q18 := ∑ j, A (x j) * (A (x j) + 1)
                                                      let q19 := RankCircuits.Cash.Proof.pre q18 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                      have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q21 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q18) q20
                                                      let q22 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q19
                                                      have q23 := @RankCircuits.Cash.Proof.aj ℝ q5 q13 (RankCircuits.Cash.Proof.node q12 q22)
                                                      have q24 := @RankCircuits.Cash.Proof.left1 _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q12 q22) q23
                                                      have q25 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ q17 q21 q24
                                                      have q26 := @RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.ge _ _ _ q25 vv
                                                      have q28 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                                      have q29 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q28
                                                      let q30 := RankCircuits.Cash.Proof.pre (A y) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                      let q31 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q30
                                                      have q32 := @RankCircuits.Cash.Proof.ajs ℝ q5 q31 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                      have q33 := @RankCircuits.Cash.Proof.normAdd _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (A y)) (@RankCircuits.Cash.Proof.normOne ℝ q5) q32
                                                      let q34 := RankCircuits.Cash.Proof.pre q4 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                      let q35 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q34
                                                      have q36 := @RankCircuits.Cash.Proof.invOther _ q5 _ _ _ q35 q33 q33 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4)
                                                      have q37 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ q36 q29 (@RankCircuits.Cash.Proof.azr ℝ q5 q35)
                                                      have q39 := fun (q27 : 0 < q3⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q37 q27
                                                      have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q43 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q41 q42 q28
                                                      have q44 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ q33 q43
                                                      let q45 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps)
                                                        (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q30)
                                                      have q46 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q44 (@RankCircuits.Cash.Proof.azl ℝ q5 q45)
                                                      have q48 := fun (q40 : q3 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 q40
                                                      have q49 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q3)
                                                      have q51 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                                                      have q52 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q28
                                                      have q53 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (A y)) q52 (@RankCircuits.Cash.Proof.azr ℝ q5 q31)
                                                      have q54 := @RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.ge _ _ _ q53 hy
                                                      have q55 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q31
                                                      have q56 := @RankCircuits.Cash.Proof.hadd _ q5 _ _ _ _ _ q51 q54 q55
                                                      have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q59 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q57 q58 q28
                                                      have q61 := fun (q50 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q45) =>
                                                        have q60 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q50 q56 q59 :); (RankCircuits.Cash.Proof.hfalse q60 :)
                                                      have q62 := Or.resolve_right (Or.imp q39 q48 (And.left (And.right q49))) q61
                                                      have q63 := @RankCircuits.Cash.Proof.preL ℝ q5 q6 RankCircuits.Cash.Proof.eps q34 q34 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q34)
                                                      have q64 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
                                                      have q65 := @RankCircuits.Cash.Proof.preR ℝ q5 q4 q19 RankCircuits.Cash.Proof.eps q19 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q19)
                                                      have q66 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q65 (@Eq.refl Bool true)
                                                      let q67 := RankCircuits.Cash.Proof.pre q6 (nat_lit 1) q34
                                                      let q68 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q67
                                                      let q69 := RankCircuits.Cash.Proof.pre q4 (nat_lit 1) q19
                                                      let q70 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q69
                                                      have q71 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q64 q66 (@RankCircuits.Cash.Proof.ajs ℝ q5 q68 q70)
                                                      have q72 := @RankCircuits.Cash.Proof.preL _ q5 q6 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q5 q34)
                                                      have q73 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 (@Eq.refl Bool true)
                                                      let q74 := RankCircuits.Cash.Proof.pre q6 (nat_lit 2) q34
                                                      let q75 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q74
                                                      have q76 := @RankCircuits.Cash.Proof.aj ℝ q5 q75 (RankCircuits.Cash.Proof.node q70 q68)
                                                      have q77 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q73 q71 q76
                                                      have q78 := @RankCircuits.Cash.Proof.hmul _ q5 _ _ _ _ _ q26 q62 q77
                                                      have q79 := @RankCircuits.Cash.Rules.div_rule ℝ q5 (2 * M + 1) q3
                                                      have q80 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q7) (@Eq.refl Bool true)
                                                      have q81 := @RankCircuits.Cash.Proof.normMul ℝ q5 2 q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q12 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q7)
                                                        (@RankCircuits.Cash.Proof.normNat ℝ q5 2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q80
                                                      have q82 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                      have q83 := @RankCircuits.Cash.Proof.normAdd _ q5 _ _ _ _ _ q81 (@RankCircuits.Cash.Proof.normOne ℝ q5) q82
                                                      have q84 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q34) rfl
                                                      have q85 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q63 rfl
                                                      have q86 := @RankCircuits.Cash.Proof.aj ℝ q5 q35 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q67)
                                                      have q87 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q84 q85 q86
                                                      have q88 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ q83 q36 q87
                                                      have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q67 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                      let q91 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q34
                                                      have q92 := @RankCircuits.Cash.Proof.both ℝ q5 q35 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q67) q91 (RankCircuits.Cash.Proof.leaf
                                                        ⟨0, 2, 0⟩ q67) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q89 q90 q28
                                                      have q93 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ (Eq.trans q79 q88) q92
                                                      have q94 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q91
                                                      have q95 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q91) (RankCircuits.Cash.Proof.leaf
                                                        ⟨0, 2, 0⟩ q67)
                                                      have q96 := @RankCircuits.Cash.Proof.right0 _ q5 _ _ _ _ _ q94 q95
                                                      have q97 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q93 q96
                                                      have q98 := @RankCircuits.Cash.Proof.preB _ q5 q6 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q34)
                                                      have q99 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q98 (@Eq.refl Bool true)
                                                      have q100 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q63 rfl
                                                      let q101 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q67
                                                      have q102 := @RankCircuits.Cash.Proof.mulR _ q5 _ _ _ _ _ _ q8 q100 (@RankCircuits.Cash.Proof.ajs ℝ q5 q12 q101)
                                                      have q103 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node q101 q12) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q74)
                                                      have q104 := @RankCircuits.Cash.Proof.mulR _ q5 _ _ _ _ _ _ q102 q99 q103
                                                      have q105 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q97 q104
                                                      have q106 := @RankCircuits.Cash.Proof.preL ℝ q5 q4 RankCircuits.Cash.Proof.eps q19 q19 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q19)
                                                      have q107 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 (@Eq.refl Bool true)
                                                      have q108 := @RankCircuits.Cash.Proof.preR ℝ q5 q6 q34 RankCircuits.Cash.Proof.eps q34 2 (@RankCircuits.Cash.Proof.epsR ℝ q5 q34)
                                                      have q109 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 (@Eq.refl Bool true)
                                                      let q110 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q69
                                                      have q111 := @RankCircuits.Cash.Proof.mulR _ q5 _ _ _ _ _ _ q109 q107 (@RankCircuits.Cash.Proof.aj ℝ q5 q75 q110)
                                                      have q112 := @RankCircuits.Cash.Proof.normPowOne _ q5 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6)
                                                      have q113 := @RankCircuits.Cash.Proof.powDouble ℝ q5 q6 1 q12 q13 q112 q11
                                                      have q114 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q13
                                                      have q115 := @RankCircuits.Cash.Proof.normAdd _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q18) q113 q114
                                                      have q116 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) q115 q111
                                                      have q117 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q118 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      let q119 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q74
                                                      have q120 := @RankCircuits.Cash.Proof.both ℝ q5 q75 q110 q119 q70 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q117 q118 q28
                                                      have q121 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ q116 q120
                                                      have q122 := @RankCircuits.Cash.Proof.aj ℝ q5 q119 (RankCircuits.Cash.Proof.node q70 q12)
                                                      have q123 := @RankCircuits.Cash.Proof.right1 _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q12 q70) q122
                                                      have q124 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q121 q123
                                                      have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q128 := @RankCircuits.Cash.Proof.both ℝ q5 q70 q12 q110 (RankCircuits.Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ q7) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q126 q127 q28
                                                      have q129 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q125 q128 q28
                                                      have q130 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ q124 q129
                                                      have q131 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q74 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      let q132 := RankCircuits.Cash.Proof.node q110 q101
                                                      have q133 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q101 q110) q127 (@RankCircuits.Cash.Proof.azr ℝ q5 q132)
                                                      have q134 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q131 q133 (@RankCircuits.Cash.Proof.aj ℝ q5 q119 q132)
                                                      have q135 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ q105 q130 q134
                                                      have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q138 := @RankCircuits.Cash.Proof.both ℝ q5 q70 q68 q110 q101 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q126 q137 q28
                                                      have q139 := @RankCircuits.Cash.Proof.both ℝ q5 q75
                                                        (RankCircuits.Cash.Proof.node q70 q68) q119 q132 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q117 q138 q28
                                                      have q141 := fun (q1 : (¬M * (1 - (2 * M + 1) / q3) ≤ M - q4 * (V + M ^ 2) :)) => have q136 := (@RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ q135
                                                        (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q140 := (@RankCircuits.Cash.Proof.hadd _ q5 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q78 q136 q139 :);
                                                        (@RankCircuits.Cash.Proof.hfalse _ q5 q140 :)
                                                      exact Classical.byContradiction q141)) ?_
  apply hasSum_le_of_sum_le (m1.sub (m2.scale _))
  intro s
  refine (sum_le_sum (fun z _ => wage z)).trans ?_
  simpa only [sum_map] using! sum_le_hasSum (s.map ⟨_,hi⟩)
    (fun z _ => mul_nonneg ((iid A).nn z) (nn z)) hf

end Burke
end OAI.NumberTheory.EllipticRank.Apex
