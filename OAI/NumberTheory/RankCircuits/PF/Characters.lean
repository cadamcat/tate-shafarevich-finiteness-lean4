-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.PF.Cold
public import OAI.NumberTheory.RankCircuits.Place.PadicAbsoluteValue
public import OAI.NumberTheory.RankCircuits.Place.Product
import Mathlib.Algebra.Category.Grp.Injective

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}


open Module NumberField


lemma extend_character {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (χ : A →+ UnitAddCircle) (h : ∀ a, f a = 0 → χ a = 0) :
    ∃ ψ : B →+ UnitAddCircle, ∀ a, ψ (f a) = χ a := by
  let u := QuotientAddGroup.lift f.ker χ (fun _ => h _)
  have := (Baer.of_divisible UnitAddCircle).injective
  obtain ⟨v,hv⟩ := Injective.out (QuotientAddGroup.kerLift f).toIntLinearMap
    (QuotientAddGroup.kerLift_injective f) u.toIntLinearMap
  exact ⟨v.toAddMonoidHom, fun a => hv (a : A ⧸ f.ker)⟩


section normed

variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

lemma detect_one (x : E) (hx : 2 ≤ ‖x‖) (c : UnitAddCircle) :
    ∃ ψ : E →+ UnitAddCircle, ψ x = c ∧ ∀ y, ‖ψ y‖ ≤ ‖y‖ / 2 := by
  obtain ⟨g,hg,hxg⟩ := exists_dual_vector ℝ x (by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 _
                                                   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                   let q3 := Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps
                                                   have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ‖x‖) q4
                                                   have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                                   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                                                   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                   have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q9
                                                   have q11 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q11
                                                   have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ‖x‖) q12 q13
                                                   have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 hx
                                                   have q16 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                                   have q17 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q10 q15 (Cash.Proof.right0 _ _ _ _ _ q11 q16)
                                                   have q18 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q20 := fun (q1 : ¬‖x‖ ≠ 0) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q7 (Classical.byContradiction q1) :);
                                                     have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q17 q18 :); (Cash.Proof.hfalse q19 :)
                                                   exact Classical.byContradiction q20))
  change g x = ‖x‖ at hxg
  let r : ℝ := AddCircle.equivIco 1 0 c
  have hr : 0 ≤ r ∧ r < 0+1 := (AddCircle.equivIco 1 0 c).property
  let u := r / ‖x‖
  refine ⟨res.comp ((AddMonoidHom.mulLeft u).comp g.toLinearMap.toAddMonoidHom), ?_, ?_⟩
  · change res (u * g x) = _
    rw [hxg, show u * ‖x‖ = r from by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 _
                                       let q2 := u * ‖x‖
                                       let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       let q5 := Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps
                                       have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 ‖x‖) q6
                                       have q8 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                       have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q7 q8
                                       have q11 := fun (q3 : ‖x‖ = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 q3
                                       let q13 := Cash.Proof.pre ‖x‖⁻¹ 1 Cash.Proof.eps
                                       have q14 := Cash.Proof.preL ‖x‖ _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
                                       have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                       have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ‖x‖) (@Cash.Proof.normAtom ℝ q4 (‖x‖⁻¹)) q15
                                       let q17 := Cash.Proof.pre ‖x‖ 1 q13
                                       have q18 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q16 q18) (@Cash.Proof.aj ℝ _ _ _)
                                       have q21 := fun (q12 : ‖x‖ * ‖x‖⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q12
                                       have q22 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 ‖x‖))
                                       have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q25 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q24
                                       have q26 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                       have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q26
                                       have q28 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                       have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ‖x‖) q27 q28
                                       have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 hx
                                       have q31 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                       have q32 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q25 q30 (Cash.Proof.right0 _ _ _ _ _ q26 q31)
                                       have q33 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q35 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) => have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q32 q33 :); (Cash.Proof.hfalse q34 :)
                                       have q36 := Or.resolve_left (Or.imp q11 q21 (And.right (And.right q22))) q35
                                       have q37 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
                                       have q38 := @ZeroLEOneClass.factZeroLtOne _ _ _ _ Real.instZeroLEOneClass (@NeZero.charZero_one _ _ q37)
                                       let q39 := (DFunLike.coe (AddCircle.equivIco 1 0) c).val
                                       let q40 := Cash.Proof.pre q39 1 Cash.Proof.eps
                                       have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q40) (@Eq.refl Bool true)
                                       have q42 := @Cash.Proof.preR ℝ _ q39 q17 Cash.Proof.eps q17 1 (@Cash.Proof.epsR ℝ q4 q17)
                                       have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
                                       let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                                       let q45 := Cash.Proof.pre q39 1 q17
                                       let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                                       have q47 := Cash.Proof.mulL _ _ _ _ _ _ q41 q43 (@Cash.Proof.ajs ℝ q4 q44 q46)
                                       have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q17) rfl
                                       let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                                       have q51 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q50
                                       let q52 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q50
                                       let q53 := Cash.Proof.node q46 q44
                                       have q54 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q48 q49 q51) q47 (@Cash.Proof.aj ℝ q4 q52 q53)
                                       have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q17) rfl
                                       let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                       have q58 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q57
                                       have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q45) (@Eq.refl Bool true)
                                       have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q40) (@Eq.refl Bool true)
                                       let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
                                       let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                       have q63 := Cash.Proof.mulL _ _ _ _ _ _ q59 q60 (@Cash.Proof.aj ℝ q4 q61 q62)
                                       let q64 := Cash.Proof.node q61 q62
                                       have q65 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q57) q64
                                       have q66 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q55 q56 q58) q63 q65
                                       have q67 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q36 q54) q66
                                       have q69 := Cash.Proof.preL q39 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
                                       have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                       have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q39) (@Cash.Proof.normAtom ℝ q4 (‖x‖⁻¹)) q70
                                       have q72 := Cash.Proof.preR ‖x‖ _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q13)
                                       have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q39 _ _ _ 1 q72) (@Eq.refl Bool true)
                                       have q74 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 r ‖x‖) q71) (@Cash.Proof.normAtom ℝ q4 ‖x‖) q73
                                       have q75 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q39) (@Cash.Proof.normNeg ℝ _ q2 q46 q61 q74 q75) (@Cash.Proof.ajs ℝ q4 q62 q61)
                                       have q77 := fun (q68 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 r) => Cash.Proof.certify _ _ _ _ q76 q68
                                       have q79 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q80 := @Cash.Proof.normNeg ℝ _ q39 q62 q44 (@Cash.Proof.normAtom ℝ q4 q39) q79
                                       have q81 := @Cash.Proof.normSub ℝ _ q2 q39 q46 q44 q53 q74 q80 (@Cash.Proof.aj ℝ q4 q46 q44)
                                       have q83 := fun (q78 : Cash.Proof.cmp Cash.Proof.Kind.gt r q2) => @Cash.Proof.certify ℝ _ Cash.Proof.Kind.gt q39 q2 q53 q81 q78
                                       have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q40) rfl
                                       have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
                                       have q87 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q50 q62 q62 q61 q64 q85 q86 (@Cash.Proof.ajs ℝ q4 q62 q61)
                                       have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q45) rfl
                                       have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
                                       have q90 := @Cash.Proof.mulL ℝ _ q61 q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q46 q44 q53 q88 q89 (@Cash.Proof.aj ℝ q4 q46 q44)
                                       have q91 := @Cash.Proof.heqMul ℝ _ q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q53 (@Cash.Proof.heqMul ℝ _ q52 q62 q64 q36 q87) q90
                                       have q92 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q91 q63) q90
                                       have q93 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q94 := Cash.Proof.both _ _ _ _ _ _ _ q93 q79 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q96 := fun (q84 : Cash.Proof.Holds Cash.Proof.Kind.gt q64) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q84 q92 q94)
                                       have q100 := fun (q1 : ¬q2 = r) => have q97 := (Or.resolve_left (Or.imp q77 q83 (Cash.Proof.neCases _ _ _ q1)) q96 :); have q98 := (Cash.Proof.hadd _ _ _ _ _ q36 q97 (@Cash.Proof.aj ℝ q4 q52 q53) :);
                                         have q99 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q67 q98 (@Cash.Proof.both ℝ _ _ q64 q52 q53 _ _ _ (@Cash.Proof.both ℝ _ _ q57 _ q50 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                         (@Eq.refl Bool true)) q18 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q94 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q99 :)
                                       exact Classical.byContradiction q100)]
    exact AddCircle.coe_equivIco
  intro y
  have h := g.le_opNorm y; rw [Real.norm_eq_abs,hg] at h
  apply (norm_res (u * g y)).trans
  rw [abs_mul, abs_of_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 _
                                  let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                    (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left hr)
                                  have q6 := fun (q4 : 0 < ‖x‖⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                    (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q4
                                  let q8 := Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps
                                  have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ‖x‖) q9
                                  have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                  have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                                  have q14 := fun (q7 : ‖x‖ ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 q7
                                  have q15 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 ‖x‖))
                                  have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                  have q18 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q17
                                  have q19 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                  have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q19
                                  have q21 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                  have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ‖x‖) q20 q21
                                  have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 hx
                                  have q24 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                  have q25 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q18 q23 (Cash.Proof.right0 _ _ _ _ _ q19 q24)
                                  have q26 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q28 := fun (q16 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) => have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q25 q26 :); (Cash.Proof.hfalse q27 :)
                                  have q29 := Or.resolve_right (Or.imp q6 q14 (And.left q15)) q28
                                  have q30 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre ‖x‖⁻¹ 1 Cash.Proof.eps)
                                  have q31 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
                                  have q32 := @ZeroLEOneClass.factZeroLtOne _ _ _ _ Real.instZeroLEOneClass (@NeZero.charZero_one _ _ q31)
                                  have q33 := Cash.Proof.preL ((DFunLike.coe (AddCircle.equivIco 1 0) c).val) _ _ _ 1 q30
                                  have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
                                  have q35 := Eq.trans (@Cash.Rules.div_rule ℝ q2 r ‖x‖) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) q34)
                                  have q36 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (DFunLike.coe (AddCircle.equivIco 1 0) c).val 1 (Cash.Proof.pre ‖x‖⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q35 q36) (@Cash.Proof.azl ℝ _ _)
                                  have q40 := fun (q1 : ¬0 ≤ u) => have q38 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q37 (Cash.Proof.negLE _ _ _ q1) :); have q39 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                                    (Cash.Proof.hmul _ _ _ _ _ q3 q29 q34) q38 q36 :); (Cash.Proof.hfalse q39 :)
                                  exact Classical.byContradiction q40) : 0 ≤ u)]
  have : u ≤ 1/2 := by (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 _
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                        let q6 := Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps
                        let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                        have q8 := @Cash.Proof.ajs ℝ q3 q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                        have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖x‖) q5 q8
                        have q10 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q9 hx
                        have q11 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                        have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                        have q13 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q6)
                        have q14 := Cash.Proof.hmul _ _ _ _ _ q10 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q11 q12 q13)
                        let q16 := ‖x‖⁻¹
                        have q18 := fun (q15 : 0 < q16) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q16 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q16) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q15
                        have q20 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖x‖) q20
                        let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                        have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q21 (@Cash.Proof.azl ℝ q3 q22)
                        have q25 := fun (q19 : ‖x‖ ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 q19
                        have q26 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 ‖x‖))
                        have q28 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                        have q30 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q29
                        have q31 := Cash.Proof.right0 _ _ _ _ _ q4 (@Cash.Proof.azl ℝ q3 q7)
                        have q32 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q30 q10 q31
                        have q34 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.ge q22) => have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q32 q28 :); (Cash.Proof.hfalse q33 :)
                        have q35 := Or.resolve_right (Or.imp q18 q25 (And.left q26)) q34
                        let q36 := Cash.Proof.pre q16 1 Cash.Proof.eps
                        have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 q36) rfl
                        have q38 := Cash.Proof.preL ‖x‖ _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q36)
                        have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q38 rfl
                        let q40 := Cash.Proof.pre ‖x‖ 1 q36
                        have q41 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) (Cash.Proof.leaf ⟨1, 0, 1⟩ q40)
                        have q42 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q14 q35 (Cash.Proof.mulL _ _ _ _ _ _ q37 q39 q41)
                        have q43 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                        have q44 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.normOne ℝ q3) q43
                        have q45 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
                        have q46 := @ZeroLEOneClass.factZeroLtOne _ _ _ _ Real.instZeroLEOneClass (@NeZero.charZero_one _ _ q45)
                        let q47 := (DFunLike.coe (AddCircle.equivIco 1 0) c).val
                        let q48 := Cash.Proof.pre q47 1 Cash.Proof.eps
                        have q49 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q47) q49
                        have q51 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
                        have q52 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q44 q50 q51) (And.right hr)
                        have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q36) rfl
                        have q54 := Cash.Proof.preL q47 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q36)
                        have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q54 (@Eq.refl Bool true)
                        let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                        let q57 := Cash.Proof.pre q47 1 q36
                        have q58 := @Cash.Proof.aj ℝ q3 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
                        have q59 := Cash.Proof.hmul _ _ _ _ _ q52 q35 (Cash.Proof.mulL _ _ _ _ _ _ q53 q55 q58)
                        have q62 := fun (q60 : ‖x‖ = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q60
                        have q64 := @Cash.Proof.cLeaf ℝ q3 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                        have q66 := @Cash.Proof.normMul ℝ _ ‖x‖ q16 q7 q56 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (@Cash.Proof.normAtom ℝ q3 ‖x‖) (@Cash.Proof.normAtom ℝ q3 q16) q65
                        have q67 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                        have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q66 q64) q67
                        have q70 := fun (q63 : ‖x‖ * q16 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q68 q63
                        have q73 := fun (q71 : Cash.Proof.Holds Cash.Proof.Kind.eq q22) => have q72 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q71 q32 q28 :); (Cash.Proof.hfalse q72 :)
                        have q74 := Or.resolve_left (Or.imp q62 q70 (And.right (And.right q26))) q73
                        have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                        have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q40) (@Eq.refl Bool true)
                        let q77 := Cash.Proof.leaf ⟨0, 1, 1⟩ q40
                        have q78 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q77
                        have q79 := Cash.Proof.heqMul _ _ _ q74 (Cash.Proof.mulL _ _ _ _ _ _ q75 q76 q78)
                        have q80 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q59 q79 (@Cash.Proof.left0 ℝ _ q56 _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q77 q56 _ _ (@Cash.Proof.ajs ℝ _ q56 _) (@Cash.Proof.aj ℝ _ _ q77))
                          (@Cash.Proof.aj ℝ _ _ _))
                        have q81 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                        have q82 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q81
                        have q83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q82 q75
                        have q84 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                        have q85 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q83) q84
                        have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                        let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                        have q88 := @Cash.Proof.normMul ℝ _ q47 q16 (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) q56 q87 (@Cash.Proof.normAtom ℝ q3 q47) (@Cash.Proof.normAtom ℝ q3 q16) q86
                        have q89 := @Cash.Proof.ajs ℝ q3 q87 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
                        have q90 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 r ‖x‖) q88) q85 q89
                        have q92 := @Cash.Proof.cLeaf ℝ q3 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q93 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q56 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) Cash.Proof.z q56 q84 (@Cash.Proof.azl ℝ q3 q56)
                        let q94 := Cash.Proof.node q56 q77
                        have q95 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q56) q77 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q56 q94 q93 (@Cash.Proof.aj ℝ q3 q56 q77)
                        have q96 := Cash.Proof.both _ _ _ _ _ _ _ q95 q92 (@Cash.Proof.azr ℝ q3 q94)
                        have q99 := fun (q1 : ¬u ≤ 1 / 2) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q90 (Cash.Proof.negLE _ _ _ q1) :); have q97 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q80 q91 q96 :);
                          have q98 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q42 q97 (@Cash.Proof.both ℝ _ _ _ q56 q77 _ _ _ (@Cash.Proof.cLeaf ℝ _ q36 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q40 _ _
                          (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q98 :)
                        exact Classical.byContradiction q99)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := DFunLike.coe g y
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q5
   let q7 := Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   have q9 := @Cash.Proof.ajs ℝ q4 q8 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ‖x‖) q6 q9
   have q11 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q10 hx
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
   have q14 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q7)
   have q15 := Cash.Proof.hmul _ _ _ _ _ q11 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q12 q13 q14)
   let q17 := ‖x‖⁻¹
   have q19 := fun (q16 : 0 < q17) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q17 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q17) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.azr ℝ _ _)) q16
   have q21 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 ‖x‖) q21
   let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q22 (@Cash.Proof.azl ℝ q4 q23)
   have q26 := fun (q20 : ‖x‖ ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 q20
   have q27 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 ‖x‖))
   have q29 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q31 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q30
   have q32 := Cash.Proof.right0 _ _ _ _ _ q5 (@Cash.Proof.azl ℝ q4 q8)
   have q33 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q31 q11 q32
   have q35 := fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.ge q23) => have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q28 q33 q29 :); (Cash.Proof.hfalse q34 :)
   have q36 := Or.resolve_right (Or.imp q19 q26 (And.left q27)) q35
   let q37 := Cash.Proof.pre q17 1 Cash.Proof.eps
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q37) rfl
   have q39 := Cash.Proof.preL ‖x‖ _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q37)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q39 rfl
   let q41 := Cash.Proof.pre ‖x‖ 1 q37
   have q42 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37) (Cash.Proof.leaf ⟨1, 0, 1⟩ q41)
   have q43 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q15 q36 (Cash.Proof.mulL _ _ _ _ _ _ q38 q40 q42)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q41) (@Eq.refl Bool true)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q37) rfl
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
   have q47 := @Cash.Proof.aj ℝ q4 q46 (Cash.Proof.leaf ⟨0, 2, 0⟩ q37)
   have q48 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q43 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q47)
   have q49 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q50 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.normOne ℝ q4) q49
   have q51 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
   have q52 := @ZeroLEOneClass.factZeroLtOne _ _ _ _ Real.instZeroLEOneClass (@NeZero.charZero_one _ _ q51)
   let q53 := (DFunLike.coe (AddCircle.equivIco 1 0) c).val
   let q54 := Cash.Proof.pre q53 1 Cash.Proof.eps
   have q55 := @Cash.Proof.cLeaf ℝ q4 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q53) q55
   have q57 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
   have q58 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q50 q56 q57) (And.right hr)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q37) rfl
   have q60 := Cash.Proof.preL q53 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q37)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q60 (@Eq.refl Bool true)
   let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   let q63 := Cash.Proof.pre q53 1 q37
   have q64 := @Cash.Proof.ajs ℝ q4 q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63)
   have q65 := Cash.Proof.hmul _ _ _ _ _ q58 q36 (Cash.Proof.mulL _ _ _ _ _ _ q59 q61 q64)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q63) (@Eq.refl Bool true)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q37) rfl
   let q68 := Cash.Proof.leaf ⟨0, 2, 0⟩ q63
   have q69 := @Cash.Proof.aj ℝ q4 q68 (Cash.Proof.leaf ⟨2, 0, 0⟩ q37)
   have q70 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q65 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q66 q67 q69)
   have q73 := fun (q71 : ‖x‖ = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q24 q71
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
   have q76 := @Cash.Proof.normMul ℝ _ ‖x‖ q17 q8 q62 q46 (@Cash.Proof.normAtom ℝ q4 ‖x‖) (@Cash.Proof.normAtom ℝ q4 q17) q75
   have q77 := @Cash.Proof.cLeaf ℝ q4 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q78 := @Cash.Proof.normNeg ℝ _ (‖x‖ * q17) q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41) q76 q77
   have q79 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
   have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q78 q79
   have q82 := fun (q74 : ‖x‖ * q17 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q80 q74
   have q85 := fun (q83 : Cash.Proof.Holds Cash.Proof.Kind.eq q23) => have q84 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q83 q33 q29 :); (Cash.Proof.hfalse q84 :)
   have q86 := Or.resolve_left (Or.imp q73 q82 (And.right (And.right q27))) q85
   have q87 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q70 q86 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q68 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q68 _)) (@Cash.Proof.aj ℝ _ _ _))
   have q88 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q68
   have q89 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ q77 q89 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q91 := Cash.Proof.right1 _ _ _ _ _ q90 (@Cash.Proof.azr ℝ q4 q68)
   have q92 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q48 q87 (Cash.Proof.right1 _ _ _ _ _ q91 q88)
   have q93 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
   let q94 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q95 := @Cash.Proof.cLeaf ℝ q4 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q95
   let q97 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
   let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q97
   have q99 := @Cash.Proof.ajs ℝ q4 q98 (Cash.Proof.leaf ⟨0, 1, 0⟩ q94)
   have q100 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) q96 q99
   have q101 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q100 q93
   have q102 := Cash.Proof.preL q17 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q94)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q53 _ _ _ 1 q102) (@Eq.refl Bool true)
   have q104 := Cash.Proof.preL q17 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q97)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL q53 _ _ _ 1 q104) (@Eq.refl Bool true)
   have q106 := Cash.Proof.mulR _ _ _ _ _ _ q103 q105 (@Cash.Proof.ajs ℝ _ _ _)
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q94) rfl
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q97) rfl
   have q109 := Cash.Proof.mulR _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj ℝ _ _ q98)
   let q110 := Cash.Proof.pre q53 1 (Cash.Proof.pre q17 1 q97)
   let q111 := Cash.Proof.leaf ⟨0, 2, 0⟩ q110
   let q112 := Cash.Proof.pre q53 1 (Cash.Proof.pre q17 1 q94)
   have q113 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q94) q98) (Cash.Proof.node q111 (Cash.Proof.leaf ⟨2, 0, 0⟩ q112))
   have q114 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q92 q101 (Cash.Proof.mulL _ _ _ _ _ _ q109 q106 q113)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q53 _ _ _ 1 q104) rfl
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q117 := @Cash.Proof.normMul ℝ _ q53 q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) q62 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) (@Cash.Proof.normAtom ℝ q4 q53) (@Cash.Proof.normAtom ℝ q4 q17) q116
   have q118 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 r ‖x‖) q117) (@Cash.Proof.normAtom ℝ q4 (|q2|)) q115
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q120 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q119
   let q121 := Cash.Proof.pre ‖y‖ 1 Cash.Proof.eps
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q121) rfl
   have q123 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ‖y‖) q120 q122
   have q124 := @Cash.Proof.cLeaf ℝ q4 q121 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q125 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 ‖y‖ 2) q123) q124
   have q126 := Cash.Proof.normSub _ _ _ _ _ q118 q125 (@Cash.Proof.aj ℝ _ _ _)
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q110) (@Eq.refl Bool true)
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q121) rfl
   let q130 := Cash.Proof.leaf ⟨0, 2, 0⟩ q121
   have q131 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ q110) q130
   have q133 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
   have q134 := @Cash.Proof.cLeaf ℝ q4 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
   have q136 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) (Cash.Proof.normNeg _ _ _ q96 q134) (@Cash.Proof.ajs ℝ q4 q98 q135)
   have q137 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q136 (And.left q133)
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q94) rfl
   have q139 := Cash.Proof.mulR _ _ _ _ _ _ q138 q108 (@Cash.Proof.aj ℝ q4 q135 q98)
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL q53 _ _ _ 1 q102) rfl
   let q141 := Cash.Proof.leaf ⟨0, 2, 0⟩ q112
   have q142 := Cash.Proof.mulR _ _ _ _ _ _ q140 q105 (@Cash.Proof.ajs ℝ q4 q141 q111)
   have q143 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q135 q98) (Cash.Proof.node q111 q141)
   have q144 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q92 q137 (Cash.Proof.mulL _ _ _ _ _ _ q139 q142 q143)
   have q145 := @Cash.Proof.aLeaf ℝ q4 q110 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q146 := Cash.Proof.leaf ⟨2, 0, 0⟩ q110
   have q147 := Cash.Proof.right0 _ _ _ _ _ q145 (@Cash.Proof.aj ℝ q4 q146 q141)
   let q148 := Cash.Proof.node q130 q98
   have q149 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q130 q98) (@Cash.Proof.aj ℝ q4 q135 q148)
   let q150 := Cash.Proof.node q146 q141
   have q151 := @Cash.Proof.aj ℝ q4 q150 (Cash.Proof.node q135 q148)
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q121) rfl
   have q154 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.normAtom ℝ q4 ‖y‖) q153
   have q155 := @Cash.Proof.cLeaf ℝ q4 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q156 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) q155
   let q157 := Cash.Proof.leaf ⟨0, 1, 0⟩ q97
   have q158 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q121) q157
   have q159 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q154 q156 q158) h
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q121) rfl
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q97) rfl
   have q162 := Cash.Proof.mulL _ _ _ _ _ _ q160 q161 (@Cash.Proof.aj ℝ _ _ _)
   have q163 := Cash.Proof.hmul _ _ _ _ _ q159 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q162
   have q164 := @Cash.Proof.cLeaf ℝ q4 q121 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q165 := @Cash.Proof.aLeaf ℝ q4 q97 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q166 := Cash.Proof.both _ _ _ _ _ _ _ q164 q165 (@Cash.Proof.azl ℝ q4 q157)
   have q167 := Cash.Proof.left1 _ _ _ _ _ q166 (@Cash.Proof.aj ℝ q4 q135 q157)
   have q168 := @Cash.Proof.aj ℝ q4 q150 (Cash.Proof.node q135 q157)
   have q171 := fun (q1 : ¬u * |q2| ≤ ‖y‖ / 2) => have q127 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q126 (Cash.Proof.negLE _ _ _ q1) :); have q132 := (Cash.Proof.hmul _ _ _ _ _ q127 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q128 q129 q131) :); have q152 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q132 q144 (Cash.Proof.both _ _ _ _ _ _ _ q147 q149 q151) :);
     have q169 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q152 q163 (Cash.Proof.left1 _ _ _ _ _ q167 q168) :); have q170 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q114 q169
     (@Cash.Proof.both ℝ _ _ _ q150 _ _ _ _ (@Cash.Proof.both ℝ _ q111 _ q146 q141 _ _ _ (@Cash.Proof.cLeaf ℝ _ q110 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q112 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.both ℝ _ _ q98 q135 q157 _ _ _ q134 q155 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q170 :)
   exact Classical.byContradiction q171)


set_option maxHeartbeats 4000000 in
lemma extend_spaced {A : Type} [AddCommGroup A] [FiniteDimensional ℝ E]
    (n : ℕ) (hn : finrank ℝ E ≤ n)
    (f : A →+ E) (χ : A →+ UnitAddCircle)
    (h : ∀ a, ‖f a‖ < 16 ^ n → f a = 0 ∧ χ a = 0) :
    ∃ ψ : E →+ UnitAddCircle, (∀ a, ψ (f a) = χ a) ∧ ∀ y, ‖ψ y‖ ≤ ‖y‖ := by
  induction n using Nat.strong_induction_on generalizing E χ with
  | h n ih =>
  by_cases trivial : ∀ a, f a = 0
  · exact ⟨0,fun a => (h a (by rw [trivial,norm_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                                                        let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                        have q6 := fun (q3 : @LT.lt ℝ _ 0 (16 ^ n)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                          (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q3
                                                        have q8 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                                        have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 16) q8
                                                        have q10 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 16, 0⟩ Cash.Proof.eps)
                                                        have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q9 q10
                                                        have q13 := fun (q7 : @LE.le ℝ _ 16 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q7
                                                        have q14 := And.left (And.right (@Cash.Rules.powFacts ℝ q4 16 n))
                                                        let q16 : ℝ := Cash.Proof.pre (16 ^ n) 1 Cash.Proof.eps
                                                        have q19 := fun (q17 : @LE.le ℝ _ 0 (16 ^ n)) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                          (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q17
                                                        have q22 := fun (q20 : @LT.lt ℝ _ 16 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 q20
                                                        have q23 := Or.imp q19 q22 (And.left (@Cash.Rules.powFacts ℝ q4 16 n))
                                                        have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                        have q26 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl) q25
                                                        have q27 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                                        have q29 := fun (q24 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 16, d := nat_lit 0 } Cash.Proof.eps)) =>
                                                          have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q26 q27 :); (Cash.Proof.hfalse q28 :)
                                                        have q30 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (16 ^ n)) q30
                                                        have q32 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                                                        have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q31 q32
                                                        have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
                                                        have q40 := fun (q1 : @Not (@LT.lt ℝ _ 0 (16 ^ n))) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (Cash.Proof.negLT _ _ _ q1) :); have q35 := (Cash.Proof.heq _ _
                                                          (Or.resolve_right q23 q29) q34 q30 :); have q38 := (fun (q15 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)) => have q37 := (Cash.Proof.hadd _ _ _ _ _ q15
                                                          (Cash.Proof.heqMul _ _ _ q35 q36) q30 :); (Cash.Proof.hfalse q37 :) :); have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q6 q13 q14) q38) q26 q27 :);
                                                          (Cash.Proof.hfalse q39 :)
                                                        exact Classical.byContradiction q40))).2.symm,fun y => by simp⟩
  push Not at trivial
  let R := {r | ∃ a, f a ≠ 0 ∧ r = ‖f a‖}
  let d := sInf R
  have low : ∀ r ∈ R, 16 ^ n ≤ r := by
    rintro _ ⟨a,ha,rfl⟩
    exact not_lt.mp fun hh => ha (h a hh).1
  have ne : R.Nonempty := ⟨_,trivial.choose,trivial.choose_spec,rfl⟩
  have hd : 16 ^ n ≤ d := le_csInf ne low
  have short y (hy : ‖f y‖ < d) : f y = 0 :=
    by_contradiction fun h => not_le.mpr hy (csInf_le ⟨_,low⟩ ⟨y,h,rfl⟩)
  obtain ⟨_,⟨a,ha,rfl⟩,hshort⟩ := exists_lt_of_csInf_lt ne (by (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2 _ _
                                                                let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                have q3 := @Cash.Proof.normAtom ℝ q2 (sInf {r | ∃ a, DFunLike.coe f a ≠ 0 ∧ r = ‖DFunLike.coe f a‖})
                                                                have q4 := Cash.Proof.normAdd _ _ _ _ _ q3 (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)
                                                                have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (sInf {r | ∃ a, DFunLike.coe f a ≠ 0 ∧ r = ‖DFunLike.coe f a‖}) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q7 := Cash.Proof.both _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                have q9 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q3 (Cash.Proof.normNeg _ _ _ q4 q7) (Cash.Proof.right1 _ _ _ _ _ q6 q8)
                                                                have q11 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q13 := fun (q1 : ¬d < d + 1) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (Cash.Proof.negLT _ _ _ q1) :); have q12 := (Cash.Proof.hadd _ _ _ _ _ q10
                                                                  (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q11 :); (Cash.Proof.hfalse q12 :)
                                                                exact Classical.byContradiction q13) : d < d+1)

  let D := ℝ ∙ f a
  have dim : finrank ℝ (E ⧸ D) < n := by
    have hr : finrank ℝ D = 1 := finrank_span_singleton ha
    have := D.finrank_quotient_add_finrank
    omega
  let m := n - 1
  have ex : (16:ℝ) ^ n = 16 ^ m * 16 := by rw [← pow_succ, show m+1=n by omega]
  have ep : (1:ℝ) ≤ 16 ^ m := one_le_pow₀ (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                                               let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                               have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                               have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 16) q4
                                               have q6 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 15, 0⟩) rfl
                                               have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                                               have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15, 0, 0⟩) (⟨15, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨15, 0, 0⟩) rfl) q9
                                               have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 15, 0⟩) (⟨15, 0, 0⟩) rfl
                                               have q13 := fun (q1 : @Not (@LE.le ℝ _ 1 16)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :);
                                                 have q12 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q10 q11 :); (Cash.Proof.hfalse q12 :)
                                               exact Classical.byContradiction q13))
  obtain ⟨u,hu,bnd⟩ := detect_one (f a) (by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2 _ _
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q3 := ‖DFunLike.coe f a‖
                                             let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                             have q5 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q5
                                             have q7 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                             have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) q6 q7
                                             have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨14, 0, 0⟩) (⟨14, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                             have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨14, 0, 0⟩) rfl) q10
                                             have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                                             have q13 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q13
                                             have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (16 ^ (n - 1))) q14 (@Cash.Proof.ajs ℝ _ _ _)
                                             have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 ep
                                             have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                             let q18 : ℝ := Cash.Proof.pre (16 ^ (n - 1)) 1 Cash.Proof.eps
                                             have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q18) (@Eq.refl Bool true)
                                             let q20 := Cash.Proof.leaf ⟨16, 0, 0⟩ q18
                                             have q21 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 16, 0⟩ Cash.Proof.eps) q20
                                             have q22 := Cash.Proof.hmul _ _ _ _ _ q16 (@Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q17 q19 q21)
                                             have q23 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨14, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 2, 0⟩) rfl
                                             have q24 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q20
                                             have q25 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 16, 0⟩ Cash.Proof.eps) q20 (Cash.Proof.leaf ⟨14, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.node
                                               (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q20) q23 q24
                                             have q26 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q11 q22 q25
                                             have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (16 ^ (n - 1))) (@Cash.Proof.normNat ℝ q4 16) q19
                                             let q28 : ℝ := Cash.Proof.pre (16 ^ n) 1 Cash.Proof.eps
                                             have q29 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (16 ^ n)) q29
                                             have q31 := @Cash.Proof.aj ℝ q4 q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
                                             have q32 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q27 q30 q31) ex
                                             have q33 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q4 q18) rfl
                                             have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
                                             have q35 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 16, 0⟩ q18) (Cash.Proof.leaf ⟨1, 0, 0⟩ q28)
                                             have q36 := Cash.Proof.heqMul _ _ _ q32 (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q35)
                                             have q37 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q26 q36 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q20 _ _ _ (@Cash.Proof.cLeaf ℝ _ q18 _ _ (@Eq.refl Bool true))
                                               (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                             have q38 := low _ (@Exists.intro A _ a (@And.intro _ _ ha (@rfl ℝ q3)))
                                             have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q30 (@Cash.Proof.ajs ℝ _ _ _)) q38
                                             have q40 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q37 q39 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q29 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                             have q42 := fun (q1 : ¬2 ≤ q3) => have q9 := (@Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q40
                                               (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q41 :)
                                             exact Classical.byContradiction q42)) (χ a)

  let π := ((1/2:ℝ) • D.mkQ).toAddMonoidHom
  have normπ y : ‖π y‖ = ‖D.mkQ y‖ / 2 := by
    change ‖(1/2:ℝ) • D.mkQ y‖ = _
    rw [norm_smul, Real.norm_eq_abs]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := ‖DFunLike.coe (Submodule.mkQ D) y‖
     let q4 := |1 / 2| * q3
     let q5 := q3 / 2
     let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q9 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 2) q8
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) q9 q10
     have q12 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre |1 / 2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (|1 / 2|)) q12
     have q14 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |1 / 2| 1 Cash.Proof.eps))
     have q15 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 1 2) q11) q13 q14
     have q17 := fun (q6 : @Eq ℝ (|1 / 2|) (1 / 2)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q15 q6
     have q19 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q20 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 1 2) q11) q19
     have q21 := Cash.Proof.normSub _ _ _ _ _ q20 q13 (@Cash.Proof.aj ℝ _ _ _)
     have q23 := fun (q18 : @Eq ℝ (|1 / 2|) (-(1 / 2))) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q18
     have q24 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 (1 / 2)))
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q27 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q26
     have q28 := And.left (And.right (@Cash.Rules.abs_rule ℝ q7 (1 / 2)))
     have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (|1 / 2|)) q20 (@Cash.Proof.ajs ℝ _ _ _)) q28
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q31 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre |1 / 2| 1 Cash.Proof.eps)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q31 (@Eq.refl Bool true)
     have q33 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre |1 / 2| 1 Cash.Proof.eps))
     have q34 := Cash.Proof.hmul _ _ _ _ _ q29 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q30 q32 q33)
     have q35 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q36 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre |1 / 2| 1 Cash.Proof.eps))
     have q37 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q27 q34 (Cash.Proof.right0 _ _ _ _ _ q35 q36)
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q31 rfl
     have q39 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |1 / 2| 1 Cash.Proof.eps))
     have q40 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q37 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q10 q38 q39)
     have q42 := fun (q25 : @Cash.Proof.Holds ℝ _ Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |1 / 2| 1 Cash.Proof.eps)))) =>
       have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q40 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :);
       (Cash.Proof.hfalse q41 :)
     have q43 := Or.resolve_right (Or.imp q17 q23 (And.right q24)) q42
     let q45 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q45) (@Eq.refl Bool true)
     have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q9 q46
     have q48 := @Cash.Proof.preL ℝ _ (|1 / 2|) Cash.Proof.eps q45 q45 1 (@Cash.Proof.epsL ℝ q7 q45)
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 (@Eq.refl Bool true)
     have q50 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (|1 / 2|)) (@Cash.Proof.normAtom ℝ q7 q3) q49
     let q51 := Cash.Proof.pre |1 / 2| 1 q45
     have q52 := @Cash.Proof.cLeaf ℝ q7 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q53 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q3 2) q47) (Cash.Proof.normNeg _ _ _ q50 q52) (@Cash.Proof.aj ℝ _ _ _)
     have q54 := fun (q44 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q5) => Cash.Proof.certify _ _ _ _ q53 q44
     have q56 := @Cash.Proof.cLeaf ℝ q7 q45 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     let q57 := Cash.Proof.leaf ⟨1, 0, 1⟩ q45
     let q58 := Cash.Proof.leaf ⟨0, 1, 1⟩ q45
     have q59 := @Cash.Proof.normNeg ℝ _ q5 q57 q58 (Eq.trans (@Cash.Rules.div_rule ℝ q7 q3 2) q47) q56
     let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
     have q61 := Cash.Proof.normSub _ _ _ _ _ q50 q59 (@Cash.Proof.ajs ℝ q7 q60 q58)
     have q62 := fun (q55 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q4) => Cash.Proof.certify _ _ _ _ q61 q55
     let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q31 rfl
     have q67 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre |1 / 2| 1 Cash.Proof.eps))
     have q68 := Cash.Proof.heqMul _ _ _ q43 (Cash.Proof.mulL _ _ _ _ _ _ q65 q66 q67)
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q45) rfl
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q48 rfl
     let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
     let q72 := Cash.Proof.leaf ⟨0, 2, 0⟩ q51
     have q73 := Cash.Proof.mulL _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj ℝ q7 q71 q72)
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q51) (@Eq.refl Bool true)
     have q75 := @Cash.Proof.mulL ℝ _ q71 q72 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q57 q64 (Cash.Proof.node q57 q64) q46 q74 (@Cash.Proof.aj ℝ q7 q57 q64)
     have q76 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q68 q73) q75
     have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q45) rfl
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q51) rfl
     have q79 := @Cash.Proof.mulL ℝ _ q57 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q58 q60 (Cash.Proof.node q58 q60) q77 q78 (@Cash.Proof.aj ℝ q7 q58 q60)
     have q80 := @Cash.Proof.cLeaf ℝ q7 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q81 := Cash.Proof.both _ _ _ _ _ _ _ q56 q80 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q83 := fun (q63 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q57 q64)) => have q82 := (Cash.Proof.hadd _ _ _ _ _ q63 (Cash.Proof.heqMul _ _ _ q76 q79) q81 :); (Cash.Proof.hfalse q82 :)
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q45) rfl
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q51) rfl
     have q87 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q45) (Cash.Proof.leaf ⟨2, 0, 0⟩ q51)
     have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q7 q45) rfl
     let q91 := Cash.Proof.leaf ⟨0, 2, 0⟩ q45
     have q92 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q91
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q31 rfl
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) q48 rfl
     let q95 := Cash.Proof.leaf ⟨4, 0, 0⟩ q51
     have q96 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre |1 / 2| 1 Cash.Proof.eps)) q95
     have q97 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q91) (Cash.Proof.node q95 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre |1 / 2| 1 Cash.Proof.eps)))
     have q98 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q89 q90 q92) (Cash.Proof.mulR _ _ _ _ _ _ q93 q94 q96) q97
     have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q45) rfl
     have q101 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q71
     have q102 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q91 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q71 (Cash.Proof.node (Cash.Proof.leaf
       ⟨0, 1, 1⟩ Cash.Proof.eps) q71) q99 q100 q101
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q51) rfl
     have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) q31 rfl
     have q105 := @Cash.Proof.aj ℝ q7 q72 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |1 / 2| 1 Cash.Proof.eps))
     have q106 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q71) (Cash.Proof.node q72 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |1 / 2| 1 Cash.Proof.eps)))
     have q107 := Cash.Proof.mulL _ _ _ _ _ _ q102 (Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q105) q106
     have q108 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q68 q98) q107
     have q111 := fun (q1 : ¬q4 = q5) => have q84 := (Or.resolve_left (Or.imp q54 q62 (Cash.Proof.neCases _ _ _ q1)) q83 :); have q88 := (Cash.Proof.hmul _ _ _ _ _ q84 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q85 q86 q87) :); have q109 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q88 q108 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q71 _ _ _ (@Cash.Proof.cLeaf ℝ _ q45 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right0 ℝ _ q72 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q51 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q109 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q19 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q110 :)
     exact Classical.byContradiction q111)

  suffices ok : ∀ y, ‖(π.comp f) y‖ < 16 ^ m →
      (π.comp f) y = 0 ∧ (χ - u.comp f) y = 0 by
    obtain ⟨v,hv,bv⟩ := ih m (by omega) (E := E ⧸ D) (by omega) (π.comp f) (χ - u.comp f) ok
    refine ⟨u + v.comp π, fun y => ?_, fun y => ?_⟩
    · exact (add_eq_of_eq_sub' (hv y))
    apply (norm_add_le _ _).trans ((add_le_add (bnd y) (bv _)).trans ?_)
    rw [normπ]
    have : ‖D.mkQ y‖ ≤ ‖y‖ := Submodule.Quotient.norm_mk_le _ _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @Cash.Proof.normAtom ℝ q3 (‖DFunLike.coe (Submodule.mkQ D) y‖)
     have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ‖DFunLike.coe (Submodule.mkQ D) y‖ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q6 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ‖y‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ‖DFunLike.coe (Submodule.mkQ D) y‖ 1 Cash.Proof.eps))
     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖y‖) (Cash.Proof.normNeg _ _ _ q4 q5) q6
     have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 this
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q9
     have q11 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre ‖y‖ 1 Cash.Proof.eps)
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q11 rfl
     have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖y‖) q10 q12
     have q14 := @Cash.Rules.div_rule ℝ q3 (‖DFunLike.coe (Submodule.mkQ D) y‖) 2
     have q15 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre ‖DFunLike.coe (Submodule.mkQ D) y‖ 1 Cash.Proof.eps)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q15 (@Eq.refl Bool true)
     have q17 := Eq.trans q14 (Cash.Proof.normMul _ _ _ _ _ q4 q10 q16)
     have q18 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ‖y‖ 2) q13) q17 (@Cash.Proof.ajs ℝ _ _ _)
     have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ‖y‖ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖y‖) q19
     have q21 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre ‖y‖ 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     have q22 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre ‖DFunLike.coe (Submodule.mkQ D) y‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre ‖y‖ 1 Cash.Proof.eps))
     have q23 := Cash.Proof.normSub _ _ _ _ _ q18 q20 (Cash.Proof.left1 _ _ _ _ _ q21 q22)
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q11 rfl
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
     have q27 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ‖DFunLike.coe (Submodule.mkQ D) y‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ‖y‖ 1 Cash.Proof.eps))
     have q30 := fun (q1 : ¬‖y‖ / 2 + ‖DFunLike.coe (Submodule.mkQ D) y‖ / 2 ≤ ‖y‖) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q28 := (Cash.Proof.hmul _ _ _ _ _ q24
       (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q26 q25 q27) :); have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q28 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
       (@Eq.refl Bool true)) q19 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q29 :)
     exact Classical.byContradiction q30)

  intro y hy
  rw [AddMonoidHom.coe_comp, Function.comp_apply, normπ] at hy
  obtain ⟨z,hz,bz⟩ := Submodule.Quotient.norm_mk_lt (D.mkQ (f y)) zero_lt_one
  have he : f y - z ∈ D := (Submodule.Quotient.eq _).mp hz.symm
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp he
  let b := y - round r • a
  have hz' : f b = 0 := by
    apply short
    have ee : f b = z + (r - round r) • f a := by
      rw [sub_smul, hr, Int.cast_smul_eq_zsmul]
      simp only [b,map_sub,map_zsmul]
      abel
    rw [ee]
    apply (norm_add_le ..).trans_lt
    rw [norm_smul, Real.norm_eq_abs]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 _
     let q2 := |r - Int.cast (round r)|
     let q3 := ‖DFunLike.coe f a‖
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q7 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q6
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q7 q8
     let q10 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q11 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q11
     have q13 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
     have q14 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 2) q9) q12 q13
     have q15 := @abs_sub_round _ _ _ Real.instIsStrictOrderedRing _ r
     have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q15
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
     have q19 := Cash.Proof.mulL _ _ _ _ _ _ q17 q18 (@Cash.Proof.aj ℝ _ _ _)
     have q20 := Cash.Proof.hmul _ _ _ _ _ q16 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q19
     have q21 := @norm_nonneg E SeminormedAddCommGroup.toSeminormedAddGroup (DFunLike.coe f a)
     have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q21
     let q23 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q23) rfl
     have q25 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q23)
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q25 rfl
     let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     let q28 := Cash.Proof.pre q2 1 q23
     have q29 := @Cash.Proof.ajs ℝ q4 q27 (Cash.Proof.leaf ⟨0, 2, 0⟩ q28)
     have q30 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q20 q22 (Cash.Proof.mulL _ _ _ _ _ _ q24 q26 q29)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (⟨9, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q32 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨9, 0, 0⟩) rfl) q31
     have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
     let q34 : ℝ := 16 ^ (n - 1)
     have q35 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q35
     have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q34) q36 (@Cash.Proof.ajs ℝ _ _ _)
     have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 ep
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     let q40 := Cash.Proof.pre q34 1 Cash.Proof.eps
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q40) (@Eq.refl Bool true)
     let q42 := Cash.Proof.leaf ⟨12, 0, 0⟩ q40
     have q43 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 12, 0⟩ Cash.Proof.eps) q42
     have q44 := Cash.Proof.hmul _ _ _ _ _ q38 (@Cash.Proof.hpos ℝ q4 (⟨12, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q39 q41 q43)
     let q45 := Cash.Proof.pre ‖z‖ 1 Cash.Proof.eps
     have q46 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 ‖z‖) q46
     let q48 := ‖DFunLike.coe (Submodule.mkQ D) (DFunLike.coe f y)‖
     let q49 := Cash.Proof.pre q48 1 Cash.Proof.eps
     let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
     have q51 := @Cash.Proof.ajs ℝ q4 q50 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q52 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q48) (@Cash.Proof.normOne ℝ q4) q51
     have q53 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
     have q54 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q45)) q50
     have q55 := Cash.Proof.normSub _ _ _ _ _ q52 q47 (Cash.Proof.left0 _ _ _ _ _ q53 q54)
     have q56 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q55 bz
     have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q49) (@Eq.refl Bool true)
     have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q45) rfl
     let q60 := Cash.Proof.leaf ⟨0, 2, 0⟩ q45
     have q61 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q60
     let q62 := Cash.Proof.leaf ⟨2, 0, 0⟩ q49
     have q63 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q60) q62
     have q64 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q58 q59 q61) q57 q63
     have q65 := Cash.Proof.hmul _ _ _ _ _ q56 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q64
     have q66 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 12, 0⟩) (⟨2, 0, 0⟩) (⟨0, 10, 0⟩) rfl
     let q67 := Cash.Proof.node q42 q60
     have q68 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q67
     have q69 := Cash.Proof.both _ _ _ _ _ _ _ q66 (@Cash.Proof.aj ℝ q4 q42 q60) q68
     have q70 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q67) q62
     have q71 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q44 q65 (Cash.Proof.right0 _ _ _ _ _ q69 q70)
     have q72 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨9, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 1, 0⟩) rfl
     have q73 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q67
     let q74 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q67
     have q75 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q67 (Cash.Proof.leaf ⟨9, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q74 q72 q73
     have q76 := Cash.Proof.right0 _ _ _ _ _ q75 (@Cash.Proof.aj ℝ q4 q74 q62)
     have q77 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q32 q71 q76
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
     let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
     have q80 := @Cash.Proof.normMul ℝ _ q2 q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q27 q79 (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 q3) q78
     have q81 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) q79
     have q82 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ‖z‖) q80 q81
     let q83 := sInf {r | ∃ a, DFunLike.coe f a ≠ 0 ∧ r = ‖DFunLike.coe f a‖}
     let q84 := Cash.Proof.pre q83 1 Cash.Proof.eps
     have q85 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q86 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q83) q85
     let q87 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
     have q88 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) (Cash.Proof.node q79 q87)
     have q89 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q79 q87) q88
     have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q45) rfl
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) (@Eq.refl Bool true)
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q84) (@Eq.refl Bool true)
     let q94 := Cash.Proof.leaf ⟨2, 0, 0⟩ q28
     let q95 := Cash.Proof.leaf ⟨0, 2, 0⟩ q84
     have q96 := Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@Cash.Proof.aj ℝ q4 q94 q95)
     let q97 := Cash.Proof.leaf ⟨2, 0, 0⟩ q45
     have q98 := @Cash.Proof.aj ℝ q4 q97 (Cash.Proof.node q94 q95)
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
     let q101 := Cash.Proof.leaf ⟨16, 0, 0⟩ q40
     have q102 := @Cash.Proof.normMul ℝ _ q34 16 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (Cash.Proof.leaf ⟨16, 0, 0⟩ Cash.Proof.eps) q101 (@Cash.Proof.normAtom ℝ q4 q34) (@Cash.Proof.normNat ℝ q4 16) q100
     let q103 : ℝ := Cash.Proof.pre (16 ^ n) 1 Cash.Proof.eps
     have q104 := @Cash.Proof.cLeaf ℝ q4 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (16 ^ n)) q104
     let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q103
     have q107 := Cash.Proof.normSub _ _ _ _ _ q102 q105 (@Cash.Proof.aj ℝ q4 q101 q106)
     have q108 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q107 ex
     have q109 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
     have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q103) rfl
     let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ q103
     have q112 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 16, 0⟩ q40) q111
     have q113 := Cash.Proof.heqMul _ _ _ q108 (Cash.Proof.mulL _ _ _ _ _ _ q109 q110 q112)
     have q115 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q83) (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.ajs ℝ _ _ _)
     have q116 := @Cash.Proof.cLeaf ℝ q4 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q117 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q116
     let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
     let q119 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
     have q120 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q118 q119)
     have q121 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q118 q119) q120
     have q122 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q115 q117 q121) hshort
     have q123 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q124 := @Cash.Rules.div_rule ℝ q4 (‖DFunLike.coe (Submodule.mkQ D) (DFunLike.coe f y)‖) 2
     have q125 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q6
     have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q49) rfl
     have q127 := @Cash.Proof.normMul ℝ _ q48 ((2)⁻¹) q50 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q49) (@Cash.Proof.normAtom ℝ q4 q48) q125 q126
     have q128 := Cash.Proof.normNeg _ _ _ (Eq.trans q124 q127) q123
     have q129 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q34) q128 (@Cash.Proof.aj ℝ _ _ _)
     have q130 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q129 hy
     have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
     have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q49) rfl
     let q133 := Cash.Proof.leaf ⟨4, 0, 0⟩ q40
     let q134 := Cash.Proof.leaf ⟨0, 2, 0⟩ q49
     have q135 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ q4 q133 q134)
     have q136 := Cash.Proof.hmul _ _ _ _ _ q130 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q135
     have q137 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q122 q136 (@Cash.Proof.both ℝ _ _ _ q133 q134 _ _ _ (@Cash.Proof.aj ℝ _ _ q133) (@Cash.Proof.left1 ℝ _ q118 q119 q134 _ _ (@Cash.Proof.aj ℝ _ q119 q134)
       (@Cash.Proof.aj ℝ _ q118 _)) (@Cash.Proof.aj ℝ _ _ _))
     have q138 := @Cash.Proof.aLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q139 := Cash.Proof.leaf ⟨2, 0, 0⟩ q84
     let q140 := Cash.Proof.node q119 q134
     have q141 := Cash.Proof.right0 _ _ _ _ _ q138 (@Cash.Proof.aj ℝ q4 q139 q140)
     let q142 := Cash.Proof.node q139 q140
     have q143 := Cash.Proof.left1 _ _ _ _ _ q141 (@Cash.Proof.aj ℝ q4 q106 q142)
     have q144 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q133) (Cash.Proof.node q106 q142)
     have q145 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q83 _ q118 q106 _ (@Cash.Proof.normAtom ℝ q4 q83) q105 (@Cash.Proof.ajs ℝ _ q118 q106)) hd
     have q146 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q145 q137 (Cash.Proof.right1 _ _ _ _ _ q143 q144)
     have q147 := @Cash.Proof.aLeaf ℝ q4 q40 (⟨0, 16, 0⟩) (⟨4, 0, 0⟩) (⟨0, 12, 0⟩) rfl
     let q148 := Cash.Proof.leaf ⟨0, 12, 0⟩ q40
     have q149 := Cash.Proof.left0 _ _ _ _ _ q147 (@Cash.Proof.aj ℝ q4 q148 q97)
     let q150 := Cash.Proof.node q148 q97
     have q151 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q150
     have q152 := @Cash.Proof.left1 ℝ _ q94 q111 q106 Cash.Proof.z q94 q104 (@Cash.Proof.azr ℝ q4 q94)
     have q153 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q154 := @Cash.Proof.right0 ℝ _ q139 q140 q95 Cash.Proof.z q140 q153 (@Cash.Proof.azl ℝ q4 q140)
     have q155 := @Cash.Proof.both ℝ _ (Cash.Proof.node q94 q111) q95 q106 q142 q94 q140 (Cash.Proof.node q94 q140) q152 q154 (@Cash.Proof.aj ℝ q4 q94 q140)
     have q156 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q150) (Cash.Proof.node q94 q140)
     have q157 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q149 q151) q155 q156
     have q159 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q160 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) rfl
     have q161 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q162 := @Cash.Proof.both ℝ _ q42 q60 q148 q97 Cash.Proof.z Cash.Proof.z Cash.Proof.z q160 q161 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q163 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q67 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q150 Cash.Proof.z Cash.Proof.z Cash.Proof.z q159 q162 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q164 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q165 := @Cash.Proof.right1 ℝ _ q119 q134 q62 Cash.Proof.z q119 q164 (@Cash.Proof.azr ℝ q4 q119)
     let q166 := Cash.Proof.node q94 q119
     have q167 := @Cash.Proof.right1 ℝ _ q94 q140 q62 q119 q166 q165 (@Cash.Proof.aj ℝ q4 q94 q119)
     have q168 := Cash.Proof.both _ _ _ _ _ _ _ q163 q167 (@Cash.Proof.azl ℝ q4 q166)
     have q171 := fun (q1 : ¬‖z‖ + q2 * q3 < d) => have q90 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q82 q86 q89) (@Cash.Proof.negLT ℝ _ _ d q1) :); have q99 := (Cash.Proof.hmul _ _ _ _ _ q90
       (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q91 q96 q98) :); have q114 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q99 q113 (@Cash.Proof.both ℝ _ q97 _ _ q111 _ _ _ (@Cash.Proof.ajs ℝ _ q97 _)
       (@Cash.Proof.left0 ℝ _ q94 q95 q111 _ _ (@Cash.Proof.aj ℝ _ q94 q111) (@Cash.Proof.aj ℝ _ _ q95)) (@Cash.Proof.aj ℝ _ _ _)) :); have q158 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q114 q146 q157 :);
       have q169 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q77 q158 q168 :); have q170 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q30 q169 (@Cash.Proof.both ℝ _ _ q27 q94 q119 _ _ _
       (@Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true)) q116 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q170 :)
     exact Classical.byContradiction q171)
  have hb := (h b (by rw [hz',norm_zero]; (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                                           let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (16 ^ n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (16 ^ n)) q4
                                           have q6 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (16 ^ n) 1 Cash.Proof.eps))
                                           have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q5 q6
                                           have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨16, 0, 0⟩) rfl) q9
                                           have q11 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (16 ^ (n - 1)) 1 Cash.Proof.eps)
                                           have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) q11 (@Eq.refl Bool true)
                                           have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (16 ^ (n - 1))) (@Cash.Proof.normNat ℝ q3 16) q12
                                           have q14 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (16 ^ (n - 1)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (16 ^ n) 1 Cash.Proof.eps))
                                           have q15 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q5 q14) ex
                                           have q16 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (16 ^ n) 1 Cash.Proof.eps)
                                           have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                           have q18 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) q11 rfl
                                           have q19 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (16 ^ n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (16 ^ (n - 1)) 1 Cash.Proof.eps))
                                           have q20 := Cash.Proof.heqMul _ _ _ q15 (Cash.Proof.mulL _ _ _ _ _ _ q17 q18 q19)
                                           have q21 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q21
                                           have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (16 ^ (n - 1))) q22 (@Cash.Proof.ajs ℝ _ _ _)
                                           have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 ep
                                           have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q26 := Cash.Proof.mulL _ _ _ _ _ _ q25 q12 (@Cash.Proof.aj ℝ _ _ _)
                                           have q27 := Cash.Proof.hmul _ _ _ _ _ q24 (@Cash.Proof.hpos ℝ q3 (⟨16, 0, 0⟩) rfl) q26
                                           have q28 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q20 q27 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                             (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                           have q29 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q10 q28 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
                                           have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (16 ^ n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q32 := fun (q1 : @Not (@LT.lt ℝ _ 0 (16 ^ n))) => have q8 := (@Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                             have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q29 q30 :); (Cash.Proof.hfalse q31 :)
                                           exact Classical.byContradiction q32))).2
  have e : f y = round r • f a :=
    sub_eq_zero.mp (by rwa [← map_zsmul, ← map_sub])
  have e' : χ y = round r • χ a :=
    sub_eq_zero.mp (by rwa [← map_zsmul, ← map_sub])
  have p0 : π (f a) = 0 := by
    change (1/2:ℝ) • D.mkQ (f a) = _
    have : D.mkQ (f a) = 0 := (Submodule.Quotient.mk_eq_zero ..).mpr (Submodule.mem_span_singleton_self _)
    rw [this,smul_zero]
  constructor
  · rw [AddMonoidHom.comp_apply,e,map_zsmul,p0,zsmul_zero]
  simp [e,e',hu]

end normed

def ball (p : Nat.Primes) (β : ℝ) : AddSubgroup (Cp p) where
  carrier := {x | ‖x‖ < exp (-β)}
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
  zero_mem' := by simp [Real.exp_pos]
  neg_mem' := by simp

abbrev LocalCode (p : Nat.Primes) (β : ℝ) := Cp p ⧸ ball p β
def localMap (p : Nat.Primes) (β : ℝ) : Cp p →+ LocalCode p β := QuotientAddGroup.mk' _

lemma local_zero (p : Nat.Primes) (β : ℝ) (x : Cp p) :
    localMap p β x = 0 ↔ ‖x‖ < exp (-β) :=
  QuotientAddGroup.eq_zero_iff _

lemma local_admits {p : Nat.Primes} {β : ℝ} (χ : LocalCode p β →+ UnitAddCircle) :
    Admits (NormedField.toAbsoluteValue _) (χ.comp (localMap p β)) β := by
  intro x
  change ‖χ (localMap p β x)‖ ≤ exp β * ‖x‖
  rcases lt_or_ge ‖x‖ (exp (-β)) with h|h
  · rw [(local_zero ..).mpr h, map_zero, norm_zero]
    positivity
  rw [Real.exp_neg] at h
  exact (circle_le_one _).trans (by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := primeFact p
                                     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                     let q5 := Cash.Proof.pre (exp β) 1 Cash.Proof.eps
                                     have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (exp β)) q4 q6
                                     have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Real.exp_pos β)
                                     let q9 := Cash.Proof.pre (exp β)⁻¹ 1 Cash.Proof.eps
                                     have q10 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ((exp β)⁻¹)) q10
                                     have q12 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖x‖) q11 q12
                                     have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 h
                                     have q15 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps)
                                     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (exp β) _ _ _ 1 q15) rfl
                                     have q17 := Cash.Proof.preL (exp β) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q9)
                                     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                     let q19 := Cash.Proof.pre (exp β) 1 q9
                                     let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                                     let q21 := Cash.Proof.pre (exp β) 1 (Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps)
                                     have q22 := @Cash.Proof.ajs ℝ q3 q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
                                     have q23 := Cash.Proof.hmul _ _ _ _ _ q8 q14 (Cash.Proof.mulR _ _ _ _ _ _ q18 q16 q22)
                                     have q24 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (exp β)) (@Cash.Proof.normAtom ℝ q3 ‖x‖) q16) q24
                                     have q26 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                                     have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q25 q26
                                     have q30 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (exp β)) q30
                                     have q32 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                     have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q31 q32
                                     have q35 := fun (q29 : exp β = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q33 q29
                                     have q37 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q20
                                     have q38 := @Cash.Proof.cLeaf ℝ q3 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                     have q40 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (exp β)) (@Cash.Proof.normAtom ℝ q3 (exp β)) (@Cash.Proof.normAtom ℝ q3 ((exp β)⁻¹))
                                     have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (exp β)) q40 q39
                                     have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q41 q38) q37
                                     have q44 := fun (q36 : exp β * (exp β)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q42 q36
                                     have q45 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 (exp β)))
                                     have q47 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q49 := fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q46 q8 q47)
                                     have q50 := Or.resolve_left (Or.imp q35 q44 (And.right (And.right q45))) q49
                                     have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                     have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q19) (@Eq.refl Bool true)
                                     have q53 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
                                     have q54 := Cash.Proof.heqMul _ _ _ q50 (Cash.Proof.mulL _ _ _ _ _ _ q51 q52 q53)
                                     have q57 := fun (q1 : ¬1 ≤ exp β * ‖x‖) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (Cash.Proof.negLE _ _ _ q1) :); have q55 := (Cash.Proof.hadd _ _ _ _ _ q28 q54
                                       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :);
                                       have q56 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q23 q55 (@Cash.Proof.both ℝ _ _ q20 _ _ _ _ _ q24 (@Cash.Proof.cLeaf ℝ _ q19 _ _ (@Eq.refl Bool true))
                                       (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q56 :)
                                     exact Classical.byContradiction q57))


set_option maxHeartbeats 4000000 in
lemma local_test (p : Nat.Primes) :
    ∃ χ : Cp p →+ UnitAddCircle, Admits (NormedField.toAbsoluteValue _) χ 0 ∧ 1/8 < ‖χ 1‖ := by
  let k := round ((p.val : ℝ) / 2)
  let r := (k : ℝ) / p.val
  let χ := res.comp ((AddMonoidHom.mulLeft r).comp (Int.castRingHom ℝ).toAddMonoidHom)
  let f := (localMap p 0).comp (Int.castRingHom _).toAddMonoidHom
  have hp : 2 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le
  have sep : 1/8 < ‖χ 1‖ := by
    change 1/8 < ‖((r * ((1:ℤ):ℝ) : ℝ) : UnitAddCircle)‖
    rw [Int.cast_one,mul_one,UnitAddCircle.norm_eq]
    rcases le_or_gt (round r) 0 with h|h <;> (first
                                              | (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                 let q3 := r - Int.cast (round r)
                                                 let q4 := |q3|
                                                 let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 have q6 := @Cash.Proof.sendCmp ℝ q5 ℤ (Cash.embeddingInt ℝ) Cash.Proof.Kind.ge (round r) 0 h
                                                 have q7 := Eq.trans (@Cash.Rules.castIntNum ℝ q5 0) (@Cash.Proof.normNatZero ℝ q5)
                                                 let q8 : ℝ := Cash.Proof.pre (Int.cast (round r)) 1 Cash.Proof.eps
                                                 have q9 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Int.cast (round r))) q9
                                                 let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                 have q12 := Cash.Proof.normSub _ _ _ _ _ q7 q10 (@Cash.Proof.azl ℝ q5 q11)
                                                 let q13 : ℝ := Nat.cast p.val
                                                 let q14 := q13⁻¹
                                                 have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q16 := q13 / 2
                                                 let q17 : ℝ := Int.cast (round q16)
                                                 let q18 := Cash.Proof.pre q14 1 Cash.Proof.eps
                                                 have q19 := Cash.Proof.preL q17 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q18)
                                                 have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 (@Eq.refl Bool true)
                                                 have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q17) (@Cash.Proof.normAtom ℝ q5 q14) q20
                                                 have q22 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (Int.cast k) q13) q21
                                                 have q23 := Cash.Proof.normSub _ _ _ _ _ q22 q10 (@Cash.Proof.ajs ℝ _ _ q11)
                                                 have q24 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q25 := Cash.Proof.pre q17 1 q18
                                                 have q26 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q27 := Cash.Proof.both _ _ _ _ _ _ _ q24 q26 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                 have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (Cash.Proof.normNeg _ _ _ q23 q27) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                   (@Cash.Proof.aj ℝ _ _ _))
                                                 have q29 := And.left (And.right (@Cash.Rules.abs_rule ℝ q5 q3))
                                                 have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 q29
                                                 have q31 := Cash.Proof.hadd _ _ _ _ _ q30 (Cash.Proof.certify _ _ _ _ q12 q6) (@Cash.Proof.left0 ℝ _ _ _ q11 _ _ q9 (@Cash.Proof.azl ℝ _ _))
                                                 have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q33 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q32
                                                 have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q35 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q34
                                                 have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q35 q32
                                                 let q37 := q16 - Int.cast (round q16)
                                                 let q38 := |q37|
                                                 let q39 := Cash.Proof.pre q38 1 Cash.Proof.eps
                                                 have q40 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q38) q40
                                                 let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                                                 have q43 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q42
                                                 have q44 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q36) q41 q43
                                                 have q45 := @abs_sub_round _ _ _ Real.instIsStrictOrderedRing _ q16
                                                 have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q44 q45
                                                 have q47 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                                 have q48 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q42
                                                 have q49 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q42 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node
                                                   (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q42) q47 q48
                                                 have q50 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q33 q46 q49
                                                 have q51 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                 have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 2) q51
                                                 have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q13) q52 (@Cash.Proof.ajs ℝ _ _ _)
                                                 have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 hp
                                                 have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 let q56 := Cash.Proof.pre q13 1 Cash.Proof.eps
                                                 have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q56) rfl
                                                 have q58 := Cash.Proof.mulL _ _ _ _ _ _ q55 q57 (@Cash.Proof.aj ℝ _ _ _)
                                                 have q59 := Cash.Proof.hmul _ _ _ _ _ q54 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q58
                                                 have q60 := Eq.trans (@Cash.Rules.div_rule ℝ q5 q13 2) (@Cash.Proof.normMul ℝ _ q13 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q13) (@Cash.Proof.invConst ℝ _ _ _ _
                                                   (@Cash.Proof.normNat ℝ q5 2) q34) q57)
                                                 let q61 := Cash.Proof.pre q17 1 Cash.Proof.eps
                                                 have q62 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q17) q62
                                                 let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
                                                 have q65 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q56) q64
                                                 have q66 := @Cash.Proof.cLeaf ℝ q5 q56 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                 have q67 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q68 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ q56) q64 (Cash.Proof.leaf ⟨0, 1, 1⟩ q56) (Cash.Proof.leaf ⟨1, 0, 0⟩ q61) Cash.Proof.z Cash.Proof.z Cash.Proof.z q66 q67
                                                   (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                 have q69 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q60 q63 q65) q68
                                                 have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q38) q69 (@Cash.Proof.aj ℝ _ _ _)
                                                 let q71 := |q37|
                                                 let q72 := -q37
                                                 have q73 := @And.right (0 ≤ q71) (q37 ≤ q71 ∧ q72 ≤ q71 ∧ (q71 = q37 ∨ q71 = q72)) (@Cash.Rules.abs_rule ℝ q5 q37)
                                                 have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q70 (And.left q73)
                                                 have q75 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q59 q74 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q66 (@Cash.Proof.azl ℝ _ _))
                                                   (@Cash.Proof.aj ℝ _ _ _))
                                                 have q76 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q50 q75 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q42 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                   (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _))
                                                 have q79 := fun (q77 : 0 < q14) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q14 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q14) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                   (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q77
                                                 have q81 := @Cash.Proof.cLeaf ℝ q5 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q13) q81
                                                 let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
                                                 have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q82 (@Cash.Proof.azl ℝ q5 q83)
                                                 have q86 := fun (q80 : q13 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 q80
                                                 have q87 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q13))
                                                 have q89 := @Cash.Proof.cLeaf ℝ q5 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q91 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q90
                                                 have q92 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q91 q54 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q51 (@Cash.Proof.azl ℝ _ _))
                                                 have q94 := fun (q88 : Cash.Proof.Holds Cash.Proof.Kind.ge q83) => have q93 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q88 q92 q89 :); (Cash.Proof.hfalse q93 :)
                                                 have q95 := Or.resolve_right (Or.imp q79 q86 (And.left q87)) q94
                                                 have q96 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q76 q95 q20
                                                 have q97 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q31 q96 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
                                                 have q98 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q99 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 8) q98
                                                 have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q101 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q99 q100
                                                 let q102 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                 have q103 := @Cash.Proof.cLeaf ℝ q5 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q104 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q103
                                                 let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q102
                                                 have q106 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 7⟩ Cash.Proof.eps) q105
                                                 have q107 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 8) q101) q104 q106
                                                 have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q5 q102) rfl
                                                 have q111 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ _ _ _)
                                                 have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q102) rfl
                                                 have q114 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                 have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) q114 rfl
                                                 have q116 := Cash.Proof.mulR _ _ _ _ _ _ q113 q115 (@Cash.Proof.ajs ℝ _ _ _)
                                                 have q118 := Cash.Proof.preL q38 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q18)
                                                 have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 (@Eq.refl Bool true)
                                                 have q120 := Cash.Proof.preL q13 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q18)
                                                 have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q120 rfl
                                                 let q122 := Cash.Proof.pre q13 1 q18
                                                 let q123 := Cash.Proof.leaf ⟨0, 1, 1⟩ q122
                                                 let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                                                 have q125 := Cash.Proof.mulL _ _ _ _ _ _ q121 q20 (@Cash.Proof.aj ℝ q5 q123 q124)
                                                 let q126 := Cash.Proof.pre q38 1 q18
                                                 let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q126
                                                 have q128 := @Cash.Proof.aj ℝ q5 q127 (Cash.Proof.node q123 q124)
                                                 have q129 := Cash.Proof.hmul _ _ _ _ _ q74 q95 (Cash.Proof.mulL _ _ _ _ _ _ q119 q125 q128)
                                                 have q133 := fun (q131 : |q3| = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q3 q4 _ q105 _ q23 q104 (@Cash.Proof.left1 ℝ _ q11 q124 q105 _ _
                                                   (@Cash.Proof.aj ℝ _ q124 q105) (@Cash.Proof.aj ℝ _ q11 _))) q131
                                                 have q136 := fun (q134 : |q3| = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ q105 _ (Cash.Proof.normNeg _ _ _ q23 q27) q104
                                                   (@Cash.Proof.left1 ℝ _ _ _ q105 _ _ (@Cash.Proof.aj ℝ _ _ q105) (@Cash.Proof.aj ℝ _ _ _))) q134
                                                 have q137 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q3))
                                                 let q139 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                 let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                                                 have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                                 have q142 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q12 q6) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q141
                                                 have q143 := @Cash.Proof.aLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 let q144 := Cash.Proof.leaf ⟨1, 0, 0⟩ q102
                                                 let q145 := Cash.Proof.node q140 q144
                                                 have q146 := Cash.Proof.left0 _ _ _ _ _ q143 (@Cash.Proof.aj ℝ q5 q11 q145)
                                                 have q147 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q30 q142 q146
                                                 have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) (@Eq.refl Bool true)
                                                 let q149 := Cash.Proof.leaf ⟨2, 0, 0⟩ q25
                                                 have q150 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q124 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q149 q96 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q148
                                                 have q151 := @Cash.Proof.aLeaf ℝ q5 q25 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q152 := Cash.Proof.node q124 q144
                                                 have q153 := @Cash.Proof.left0 ℝ _ q140 q144 q149 q124 q152 q151 (@Cash.Proof.aj ℝ q5 q124 q144)
                                                 have q154 := Cash.Proof.left1 _ _ _ _ _ q153 (@Cash.Proof.aj ℝ q5 q11 q152)
                                                 have q155 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q147 q150 q154
                                                 have q157 := fun (q138 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q139 (Cash.Proof.node q140 q105))) => have q156 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q138 q155
                                                   (@Cash.Proof.both ℝ _ q139 _ q11 q152 _ _ _ q9 (@Cash.Proof.both ℝ _ q140 q105 q124 q144 _ _ _ (@Cash.Proof.cLeaf ℝ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q102 _ _
                                                   (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q156 :)
                                                 have q158 := Or.resolve_right (Or.imp q133 q136 (And.right q137)) q157
                                                 have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                                 have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
                                                 have q161 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q102) rfl
                                                 have q162 := @Cash.Proof.mulL ℝ _ q124 q105 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q140 q144 q145 q160 q161 (@Cash.Proof.aj ℝ q5 q140 q144)
                                                 have q163 := @Cash.Proof.mulL ℝ _ q11 (Cash.Proof.node q124 q105) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q139 q145 (Cash.Proof.node q139 q145) q159 q162 (@Cash.Proof.aj ℝ q5 q139 q145)
                                                 let q164 := Cash.Proof.node q127 q139
                                                 let q165 := Cash.Proof.pre q4 2 Cash.Proof.eps
                                                 let q166 := Cash.Proof.leaf ⟨0, 8, 0⟩ q165
                                                 have q167 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q127 q139) (@Cash.Proof.aj ℝ q5 q164 q166)
                                                 have q168 := @Cash.Proof.left1 ℝ _ q123 q124 q140 Cash.Proof.z q123 q26 (@Cash.Proof.azr ℝ q5 q123)
                                                 have q169 := @Cash.Proof.aLeaf ℝ q5 q102 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 let q170 := Cash.Proof.leaf ⟨2, 0, 0⟩ q102
                                                 have q171 := Cash.Proof.both _ _ _ _ _ _ _ q168 q169 (@Cash.Proof.aj ℝ q5 q123 q170)
                                                 let q172 := Cash.Proof.node q123 q170
                                                 have q173 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q164 q166) q172
                                                 have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q39) (@Eq.refl Bool true)
                                                 have q177 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q39)
                                                 have q178 := Cash.Proof.hmul _ _ _ _ _ q46 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q175 q176 q177)
                                                 have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q18) rfl
                                                 have q180 := Cash.Proof.preR q38 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q18)
                                                 have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q180 (@Eq.refl Bool true)
                                                 let q182 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                                 have q183 := @Cash.Proof.ajs ℝ q5 q182 (Cash.Proof.leaf ⟨0, 2, 0⟩ q126)
                                                 have q184 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q95 q178 (Cash.Proof.mulR _ _ _ _ _ _ q179 q181 q183)
                                                 have q185 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q126) (@Eq.refl Bool true)
                                                 have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q18) rfl
                                                 let q187 := Cash.Proof.leaf ⟨0, 1, 0⟩ q126
                                                 let q188 := Cash.Proof.leaf ⟨1, 0, 1⟩ q18
                                                 have q189 := Cash.Proof.mulL _ _ _ _ _ _ q185 q186 (@Cash.Proof.aj ℝ q5 q187 q188)
                                                 have q190 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q184 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q189
                                                 have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q165) rfl
                                                 have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
                                                 have q193 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q97 q97 q192
                                                 have q194 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q193 (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) q191
                                                 let q195 := Cash.Proof.leaf ⟨8, 0, 0⟩ q165
                                                 let q196 := Cash.Proof.node q188 q195
                                                 have q197 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q188 q195) (@Cash.Proof.aj ℝ q5 q187 q196)
                                                 have q198 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q190 q194 q197
                                                 have q199 := @Cash.Proof.cLeaf ℝ q5 q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q200 := @Cash.Proof.left0 ℝ _ q127 q139 q187 Cash.Proof.z q139 q199 (@Cash.Proof.azl ℝ q5 q139)
                                                 have q201 := @Cash.Proof.cLeaf ℝ q5 q165 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                 have q202 := @Cash.Proof.right1 ℝ _ q188 q195 q166 Cash.Proof.z q188 q201 (@Cash.Proof.azr ℝ q5 q188)
                                                 let q203 := Cash.Proof.node q139 q188
                                                 have q204 := @Cash.Proof.both ℝ _ q164 q166 q187 q196 q139 q188 q203 q200 q202 (@Cash.Proof.aj ℝ q5 q139 q188)
                                                 have q205 := Cash.Proof.left0 _ _ _ _ _ q204 (@Cash.Proof.aj ℝ q5 q203 q172)
                                                 have q209 := fun (q207 : q13 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q84 q207
                                                 have q211 := @Cash.Proof.cLeaf ℝ q5 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 rfl
                                                 have q213 := @Cash.Proof.normMul ℝ _ q13 q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) q182 (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) (@Cash.Proof.normAtom ℝ q5 q13) (@Cash.Proof.normAtom ℝ q5 q14) q212
                                                 have q214 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q122)
                                                 have q215 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q213 q211) q214
                                                 have q217 := fun (q210 : q13 * q14 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q215 q210
                                                 have q220 := fun (q218 : Cash.Proof.Holds Cash.Proof.Kind.eq q83) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q83 _ _ q218 q92 q89)
                                                 have q221 := Or.resolve_left (Or.imp q209 q217 (And.right (And.right q87))) q220
                                                 have q222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q223 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q122) (@Eq.refl Bool true)
                                                 let q224 := Cash.Proof.leaf ⟨1, 0, 3⟩ q122
                                                 have q225 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 3⟩ Cash.Proof.eps) q224
                                                 have q226 := Cash.Proof.heqMul _ _ _ q221 (Cash.Proof.mulL _ _ _ _ _ _ q222 q223 q225)
                                                 have q227 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q18) rfl
                                                 have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q120 rfl
                                                 let q229 := Cash.Proof.leaf ⟨1, 0, 1⟩ q122
                                                 have q230 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18) q229
                                                 have q231 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q59 q95 (Cash.Proof.mulL _ _ _ _ _ _ q227 q228 q230)
                                                 have q232 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q18) rfl
                                                 have q233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q122) rfl
                                                 let q234 := Cash.Proof.leaf ⟨0, 1, 1⟩ q18
                                                 have q235 := Cash.Proof.mulL _ _ _ _ _ _ q232 q233 (@Cash.Proof.aj ℝ q5 q234 q224)
                                                 have q236 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q231 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q235
                                                 have q237 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 3⟩ Cash.Proof.eps) q234
                                                 have q238 := @Cash.Proof.aLeaf ℝ q5 q122 (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) rfl
                                                 have q239 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 3⟩ Cash.Proof.eps) q234) q229
                                                 have q240 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q226 q236 (Cash.Proof.both _ _ _ _ _ _ _ q237 q238 q239)
                                                 have q241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q242 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q102) rfl
                                                 have q243 := Cash.Proof.mulL _ _ _ _ _ _ q241 q242 (@Cash.Proof.aj ℝ _ _ _)
                                                 have q245 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                                 have q246 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 3⟩ Cash.Proof.eps) q234 (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) Cash.Proof.z q234 q245 (@Cash.Proof.azl ℝ q5 q234)
                                                 let q247 := Cash.Proof.leaf ⟨0, 2, 0⟩ q102
                                                 have q248 := @Cash.Proof.aj ℝ q5 q234 (Cash.Proof.node q229 q247)
                                                 have q249 := Cash.Proof.both _ _ _ _ _ _ _ q246 (@Cash.Proof.aj ℝ q5 q229 q247) q248
                                                 have q253 := fun (q1 : ¬1 / 8 < q4) => have q108 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q107 (Cash.Proof.negLT _ _ _ q1) :); have q112 := (Cash.Proof.hmul _ _ _ _ _ q108
                                                   (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) q111 :); have q117 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q97 q112 q116 :);
                                                   have q130 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q117 q129 (@Cash.Proof.both ℝ _ _ _ q127 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ q127) (@Cash.Proof.ajs ℝ _ _ _)
                                                   (@Cash.Proof.aj ℝ _ _ _)) :); have q174 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q130 (Cash.Proof.heqMul _ _ _ q158 q163) (Cash.Proof.both _ _ _ _ _ _ _ q167 q171 q173) :);
                                                   have q206 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q174 q198 q205 :); have q244 := (Cash.Proof.hmul _ _ _ _ _ q108 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q243 :);
                                                   have q250 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q240 q244 q249 :); have q251 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q206 q250
                                                   (@Cash.Proof.both ℝ _ q203 q172 q234 _ q139 _ q139 (@Cash.Proof.left1 ℝ _ q139 q188 q234 _ q139 (@Cash.Proof.cLeaf ℝ _ q18 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q139))
                                                   (@Cash.Proof.both ℝ _ q123 q170 q229 q247 _ _ _ (@Cash.Proof.cLeaf ℝ _ q122 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q102 _ _ (@Eq.refl Bool true))
                                                   (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q139)) :); have q252 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q12 q6) q251 q24 :);
                                                   (Cash.Proof.hfalse q252 :)
                                                 exact Classical.byContradiction q253)
                                              | (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                 let q3 := |r - Int.cast (round r)|
                                                 let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 let q6 : ℝ := Nat.cast p.val
                                                 let q7 := q6⁻¹
                                                 have q9 := fun (q4 : 0 < q7) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                   (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q4
                                                 let q11 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                 have q12 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) q12
                                                 let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                 have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q13 (@Cash.Proof.azl ℝ q5 q14)
                                                 have q17 := fun (q10 : q6 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 q10
                                                 have q18 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q6))
                                                 have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q21 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q20
                                                 have q22 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                 have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 2) q22
                                                 have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) q23 (@Cash.Proof.ajs ℝ _ _ _)
                                                 have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 hp
                                                 have q26 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q21 q25 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q22 (@Cash.Proof.azl ℝ _ _))
                                                 have q27 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q29 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.ge q14) => have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q26 q27 :); (Cash.Proof.hfalse q28 :)
                                                 have q30 := Or.resolve_right (Or.imp q9 q17 (And.left q18)) q29
                                                 have q31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 have q32 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q33 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q32
                                                 have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q33 q34
                                                 let q36 := q6 / 2
                                                 let q37 := q36 - Int.cast (round q36)
                                                 let q38 := |q37|
                                                 let q39 := Cash.Proof.pre q38 1 Cash.Proof.eps
                                                 have q40 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q38) q40
                                                 have q42 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                                                 have q43 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q35) q41 q42
                                                 have q44 := @abs_sub_round _ _ _ Real.instIsStrictOrderedRing _ q36
                                                 have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 q44
                                                 have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q39) (@Eq.refl Bool true)
                                                 have q48 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q39)
                                                 have q49 := Cash.Proof.hmul _ _ _ _ _ q45 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q46 q47 q48)
                                                 let q50 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                                 have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q50) rfl
                                                 have q52 := Cash.Proof.preR q38 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q50)
                                                 have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q52 (@Eq.refl Bool true)
                                                 let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                                                 let q55 := Cash.Proof.pre q38 1 q50
                                                 have q56 := @Cash.Proof.ajs ℝ q5 q54 (Cash.Proof.leaf ⟨0, 2, 0⟩ q55)
                                                 have q57 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q30 q49 (Cash.Proof.mulR _ _ _ _ _ _ q51 q53 q56)
                                                 have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                                 have q60 := Cash.Proof.mulL _ _ _ _ _ _ q58 q59 (@Cash.Proof.aj ℝ _ _ _)
                                                 have q61 := Cash.Proof.hmul _ _ _ _ _ q25 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q60
                                                 have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q50) rfl
                                                 have q63 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
                                                 have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q63 rfl
                                                 let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                                                 let q66 := Cash.Proof.pre q6 1 q50
                                                 let q67 := Cash.Proof.leaf ⟨1, 0, 1⟩ q66
                                                 have q68 := Cash.Proof.mulL _ _ _ _ _ _ q62 q64 (@Cash.Proof.aj ℝ q5 q65 q67)
                                                 have q69 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q61 q30 q68
                                                 have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q5 q50) rfl
                                                 have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q66) (@Eq.refl Bool true)
                                                 let q72 := Cash.Proof.leaf ⟨0, 3, 1⟩ q50
                                                 have q73 := @Cash.Proof.aj ℝ q5 q72 (Cash.Proof.leaf ⟨3, 0, 3⟩ q66)
                                                 have q74 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q69 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q70 q71 q73)
                                                 have q75 := Eq.trans (@Cash.Rules.div_rule ℝ q5 q6 2) (@Cash.Proof.normMul ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) (@Cash.Proof.invConst ℝ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) q32) q59)
                                                 let q76 : ℝ := Int.cast (round q36)
                                                 let q77 := Cash.Proof.pre q76 1 Cash.Proof.eps
                                                 have q78 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q76) q78
                                                 let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q77
                                                 have q81 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q11) q80
                                                 have q82 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                 have q83 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                                                 have q85 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ q11) q80 (Cash.Proof.leaf ⟨0, 1, 1⟩ q11) q84 Cash.Proof.z Cash.Proof.z Cash.Proof.z q82 q83 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                 have q86 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q75 q79 q81) q85
                                                 have q87 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                 have q88 := Cash.Proof.both _ _ _ _ _ _ _ q87 q78 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                 have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q38) (Cash.Proof.normNeg _ _ _ q86 q88) (@Cash.Proof.aj ℝ _ _ _)
                                                 let q90 := |q37|
                                                 let q91 := -q37
                                                 have q92 := @And.right (0 ≤ q90) (q37 ≤ q90 ∧ q91 ≤ q90 ∧ (q90 = q37 ∨ q90 = q91)) (@Cash.Rules.abs_rule ℝ q5 q37)
                                                 have q93 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q89 (And.left (And.right q92))
                                                 have q94 := Cash.Proof.preL q38 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
                                                 have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 (@Eq.refl Bool true)
                                                 have q96 := Cash.Proof.preL q76 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
                                                 have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q96 (@Eq.refl Bool true)
                                                 let q98 := Cash.Proof.pre q76 1 q50
                                                 let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q98
                                                 have q100 := Cash.Proof.mulL _ _ _ _ _ _ q64 q97 (@Cash.Proof.aj ℝ q5 q67 q99)
                                                 have q101 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) (Cash.Proof.node q67 q99)
                                                 have q102 := Cash.Proof.hmul _ _ _ _ _ q93 q30 (Cash.Proof.mulL _ _ _ _ _ _ q95 q100 q101)
                                                 have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q55) (@Eq.refl Bool true)
                                                 have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q66) rfl
                                                 have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q98) (@Eq.refl Bool true)
                                                 let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                                                 let q107 := Cash.Proof.leaf ⟨0, 2, 0⟩ q98
                                                 have q108 := Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@Cash.Proof.aj ℝ q5 q106 q107)
                                                 let q109 := Cash.Proof.leaf ⟨2, 0, 0⟩ q55
                                                 have q110 := @Cash.Proof.aj ℝ q5 q109 (Cash.Proof.node q106 q107)
                                                 have q111 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q102 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q103 q108 q110)
                                                 have q112 := @Cash.Proof.aLeaf ℝ q5 q66 (⟨3, 0, 3⟩) (⟨1, 0, 0⟩) (⟨7, 0, 3⟩) rfl
                                                 let q113 := Cash.Proof.leaf ⟨7, 0, 3⟩ q66
                                                 have q114 := Cash.Proof.right0 _ _ _ _ _ q112 (@Cash.Proof.aj ℝ q5 q113 q107)
                                                 let q115 := Cash.Proof.node q113 q107
                                                 have q116 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q109 q72) q115
                                                 have q117 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q72 q109) q114 q116
                                                 have q118 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q74 q111 q117
                                                 have q119 := Eq.trans (@Cash.Rules.castIntNum ℝ q5 0) (@Cash.Proof.normNatZero ℝ q5)
                                                 have q120 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                 have q121 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ q119 (@Cash.Proof.normOne ℝ q5) q120
                                                 have q122 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q123 := Cash.Proof.normNeg (Cash.Proof.node (Int.cast 0) Cash.Proof.eps) _ _ q121 q122
                                                 have q124 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Int.cast (round r))) q123 (@Cash.Proof.ajs ℝ _ _ _)
                                                 have q125 := @Cash.Proof.sendGap ℝ q5 ℤ (Cash.embeddingInt ℝ) 0 (round r) rfl h
                                                 have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 let q127 : ℝ := Cash.Proof.pre (Int.cast (round r)) 1 Cash.Proof.eps
                                                 have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q127) rfl
                                                 have q129 := Cash.Proof.mulL _ _ _ _ _ _ q126 q128 (@Cash.Proof.aj ℝ _ _ _)
                                                 have q130 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q124 q125) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q129
                                                 have q131 := @Cash.Proof.ajs ℝ q5 q109 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                 let q132 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q109
                                                 let q133 := Cash.Proof.leaf ⟨2, 0, 0⟩ q127
                                                 have q134 := Cash.Proof.right0 _ _ _ _ _ q131 (@Cash.Proof.aj ℝ q5 q132 q133)
                                                 let q135 := Cash.Proof.node q132 q133
                                                 have q136 := Cash.Proof.left0 _ _ _ _ _ q134 (@Cash.Proof.aj ℝ q5 q135 q72)
                                                 have q137 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q135 q72) q115
                                                 have q138 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q118 q130 (Cash.Proof.left0 _ _ _ _ _ q136 q137)
                                                 have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q50) rfl
                                                 have q140 := Cash.Proof.hmul _ _ _ _ _ q30 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q139
                                                 have q141 := @Cash.Proof.aLeaf ℝ q5 q50 (⟨0, 3, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) rfl
                                                 let q142 := Cash.Proof.node q135 q65
                                                 have q143 := @Cash.Proof.left1 ℝ _ q135 q72 (Cash.Proof.leaf ⟨1, 0, 1⟩ q50) q65 q142 q141 (@Cash.Proof.aj ℝ q5 q135 q65)
                                                 have q144 := Cash.Proof.left0 _ _ _ _ _ q143 (@Cash.Proof.aj ℝ q5 q142 q115)
                                                 have q145 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q138 q140 q144
                                                 have q148 := fun (q146 : q6 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q15 q146
                                                 have q150 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                                 have q152 := @Cash.Proof.normMul ℝ _ q6 q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) q54 q106 (@Cash.Proof.normAtom ℝ q5 q6) (@Cash.Proof.normAtom ℝ q5 q7) q151
                                                 have q153 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
                                                 have q154 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q152 q150) q153
                                                 have q156 := fun (q149 : q6 * q7 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q154 q149
                                                 have q159 := fun (q157 : Cash.Proof.Holds Cash.Proof.Kind.eq q14) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q14 _ _ q157 q26 q27)
                                                 have q160 := Or.resolve_left (Or.imp q148 q156 (And.right (And.right q18))) q159
                                                 have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 3⟩) (⟨7, 0, 3⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨7, 0, 3⟩) (⟨0, 7, 3⟩) (@Cash.Proof.epsR ℝ q5 q66) rfl
                                                 let q163 := Cash.Proof.leaf ⟨0, 7, 3⟩ q66
                                                 have q164 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨7, 0, 3⟩ Cash.Proof.eps) q163
                                                 have q165 := Cash.Proof.heqMul _ _ _ q160 (Cash.Proof.mulL _ _ _ _ _ _ q161 q162 q164)
                                                 have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
                                                 let q167 := Cash.Proof.leaf ⟨1, 0, 0⟩ q98
                                                 have q168 := @Cash.Proof.normMul ℝ _ q76 q7 q84 q54 q167 (@Cash.Proof.normAtom ℝ q5 q76) (@Cash.Proof.normAtom ℝ q5 q7) q166
                                                 have q169 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (Int.cast k) q6) q168
                                                 have q170 := @Cash.Proof.cLeaf ℝ q5 q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q171 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Int.cast (round r))) q170
                                                 let q172 := Cash.Proof.leaf ⟨0, 1, 0⟩ q127
                                                 have q173 := Cash.Proof.normSub _ _ _ _ _ q169 q171 (@Cash.Proof.ajs ℝ q5 q167 q172)
                                                 have q174 := @Cash.Proof.cLeaf ℝ q5 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q175 := @Cash.Proof.cLeaf ℝ q5 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q176 := @Cash.Proof.both ℝ _ q172 q167 (Cash.Proof.leaf ⟨1, 0, 0⟩ q127) q99 Cash.Proof.z Cash.Proof.z Cash.Proof.z q174 q175 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                 have q177 := @Cash.Proof.cLeaf ℝ q5 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q178 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q127) q99 q172 q167 Cash.Proof.z Cash.Proof.z Cash.Proof.z q170 q177 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                 have q179 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q173 q176) q178
                                                 have q180 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q179 (@Cash.Proof.right1 ℝ _ q172 q167 _ _ _ (@Cash.Proof.ajs ℝ _ _ q167) (@Cash.Proof.aj ℝ _ q172 _))
                                                 have q181 := @Cash.Rules.abs_rule ℝ q5 (r - Int.cast (round r))
                                                 have q182 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q180 (And.left (And.right (And.right q181)))
                                                 have q183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q127) rfl
                                                 have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q98) rfl
                                                 let q185 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                 have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q185) rfl
                                                 let q187 := Cash.Proof.leaf ⟨2, 0, 0⟩ q98
                                                 let q188 := Cash.Proof.leaf ⟨2, 0, 0⟩ q185
                                                 have q189 := Cash.Proof.mulL _ _ _ _ _ _ q184 q186 (@Cash.Proof.aj ℝ q5 q187 q188)
                                                 let q190 := Cash.Proof.leaf ⟨0, 2, 0⟩ q127
                                                 have q191 := @Cash.Proof.aj ℝ q5 q190 (Cash.Proof.node q187 q188)
                                                 have q192 := Cash.Proof.hmul _ _ _ _ _ q182 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q183 q189 q191)
                                                 have q193 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q165 q192 (@Cash.Proof.both ℝ _ _ q163 q190 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q190) (@Cash.Proof.right0 ℝ _ q187 q188 q163 _ _
                                                   (@Cash.Proof.aj ℝ _ q163 q187) (@Cash.Proof.aj ℝ _ _ q188)) (@Cash.Proof.aj ℝ _ _ _))
                                                 have q194 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q195 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 8) q194
                                                 have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q197 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q195 q196
                                                 have q198 := @Cash.Proof.cLeaf ℝ q5 q185 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q199 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q198
                                                 have q200 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q185)
                                                 have q201 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 8) q197) q199 q200
                                                 have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q185) rfl
                                                 have q205 := Cash.Proof.mulL _ _ _ _ _ _ q203 q204 (@Cash.Proof.aj ℝ _ _ _)
                                                 have q207 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨7, 0, 3⟩) (⟨1, 0, 3⟩) (⟨2, 0, 0⟩) rfl
                                                 have q208 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q190
                                                 let q209 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q190
                                                 have q210 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨7, 0, 3⟩ Cash.Proof.eps) q190 (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q209 q207 q208
                                                 have q211 := @Cash.Proof.cLeaf ℝ q5 q185 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                 let q212 := Cash.Proof.node q163 q187
                                                 have q213 := Cash.Proof.left1 _ _ _ _ _ q211 (@Cash.Proof.azr ℝ q5 q212)
                                                 have q214 := Cash.Proof.both _ _ _ _ _ _ _ q210 q213 (@Cash.Proof.aj ℝ q5 q209 q212)
                                                 have q216 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q217 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q109 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q109 q216 (@Cash.Proof.azl ℝ q5 q109)
                                                 have q218 := @Cash.Proof.cLeaf ℝ q5 q127 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                 have q219 := @Cash.Proof.both ℝ _ q132 q133 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q190 q109 Cash.Proof.z q109 q217 q218 (@Cash.Proof.azr ℝ q5 q109)
                                                 have q220 := @Cash.Proof.left0 ℝ _ q135 q65 q209 q109 (Cash.Proof.node q109 q65) q219 (@Cash.Proof.aj ℝ q5 q109 q65)
                                                 have q221 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨7, 0, 3⟩) (⟨0, 7, 3⟩) rfl
                                                 have q222 := @Cash.Proof.cLeaf ℝ q5 q98 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q223 := @Cash.Proof.both ℝ _ q113 q107 q163 q187 Cash.Proof.z Cash.Proof.z Cash.Proof.z q221 q222 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                 have q224 := Cash.Proof.both _ _ _ _ _ _ _ q220 q223 (@Cash.Proof.azr ℝ q5 (Cash.Proof.node q109 q65))
                                                 have q227 := fun (q1 : ¬1 / 8 < q3) => have q202 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q201 (Cash.Proof.negLT _ _ _ q1) :); have q206 := (Cash.Proof.hmul _ _ _ _ _ q202
                                                   (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q205 :); have q215 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q193 q206 q214 :);
                                                   have q225 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q145 q215 q224 :); have q226 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q57 q225
                                                   (@Cash.Proof.both ℝ _ _ q54 q109 q65 _ _ _ (@Cash.Proof.cLeaf ℝ _ q55 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q50 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :);
                                                   (Cash.Proof.hfalse q226 :)
                                                 exact Classical.byContradiction q227))
  have kernel (n : ℤ) (hn : f n = 0) : χ n = 0 := by
    have h := (local_zero p 0 n).mp hn; rw [neg_zero,Real.exp_zero] at h
    obtain ⟨t,rfl⟩ := not_not.mp (mt cp_norm_int_unit.mpr h.ne)
    change ((r * (((p.val:ℤ)*t : ℤ):ℝ) : ℝ) : UnitAddCircle) = 0
    rw [show r * _ = (((k*t:ℤ)):ℝ) from by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := r * Int.cast (Nat.cast p.val * t)
                                            let q3 : ℝ := Int.cast (k * t)
                                            let q5 : ℝ := Nat.cast p.val
                                            let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            let q7 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                            have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q8
                                            have q10 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                            have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q9 q10
                                            have q13 := fun (q4 : q5 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q4
                                            let q15 := q5⁻¹
                                            have q16 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q15 1 Cash.Proof.eps)
                                            have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q16) rfl
                                            have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) (@Cash.Proof.normAtom ℝ q6 q15) q17
                                            have q19 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q5 1 (Cash.Proof.pre q15 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q18 q19) (@Cash.Proof.aj ℝ _ _ _)
                                            have q22 := fun (q14 : q5 * q15 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q20 q14
                                            have q23 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q5))
                                            have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                            have q26 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q25
                                            have q27 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                            have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 2) q27
                                            have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q28 (@Cash.Proof.ajs ℝ _ _ _)
                                            have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 hp
                                            have q31 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q26 q30 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q27 (@Cash.Proof.azl ℝ _ _))
                                            have q32 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q34 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) => have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q31 q32 :); (Cash.Proof.hfalse q33 :)
                                            have q35 := Or.resolve_left (Or.imp q13 q22 (And.right (And.right q23))) q34
                                            have q36 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Int.cast t) 1 Cash.Proof.eps)
                                            have q37 := Cash.Proof.preL q5 _ _ _ 1 (Cash.Proof.preL q15 _ _ _ 1 q36)
                                            have q38 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q39 : ℝ := Int.cast (round (q5 / 2))
                                            have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q39 _ _ _ 1 q37) rfl
                                            let q41 := Cash.Proof.pre q39 1 (Cash.Proof.pre (Int.cast t) 1 Cash.Proof.eps)
                                            have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q41) (@Eq.refl Bool true)
                                            let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                                            let q44 := Cash.Proof.pre q39 1 (Cash.Proof.pre q5 1 (Cash.Proof.pre q15 1 (Cash.Proof.pre (Int.cast t) 1 Cash.Proof.eps)))
                                            let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                                            have q46 := Cash.Proof.mulL _ _ _ _ _ _ q42 q40 (@Cash.Proof.ajs ℝ q6 q43 q45)
                                            have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q39 _ _ _ 1 q36) rfl
                                            have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q39) (@Cash.Proof.normAtom ℝ q6 (Int.cast t)) q48
                                            have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q39 _ _ _ 1 q16) rfl
                                            have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q39) (@Cash.Proof.normAtom ℝ q6 q15) q50
                                            have q52 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (Int.cast k) q5) q51
                                            have q53 := Eq.trans (@Cash.Rules.castIntNat ℝ q6 p.val) (@Cash.Proof.normAtom ℝ q6 q5)
                                            have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q36) rfl
                                            have q55 := Cash.Proof.normMul _ _ _ _ _ q53 (@Cash.Proof.normAtom ℝ q6 (Int.cast t)) q54
                                            have q56 := Eq.trans (@Cash.Rules.castIntMul ℝ q6 (Nat.cast p.val) t) q55
                                            have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q39 _ _ _ 1 (@Cash.Proof.preR ℝ _ q5 _ _ _ 1 (Cash.Proof.preL q15 _ _ _ 1 q36))) rfl
                                            have q58 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                            have q60 := @Cash.Proof.normNeg ℝ _ q2 q59 q45 (Cash.Proof.normMul _ _ _ _ _ q52 q56 q57) q58
                                            have q61 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castIntMul ℝ q6 k t) q49) q60 (@Cash.Proof.ajs ℝ q6 q43 q45)
                                            have q62 := fun (q47 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q61 q47
                                            have q64 := @Cash.Proof.cLeaf ℝ q6 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
                                            have q66 := @Cash.Proof.normNeg ℝ _ q3 q43 q65 (Eq.trans (@Cash.Rules.castIntMul ℝ q6 k t) q49) q64
                                            have q67 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q52 q56 q57) q66 (@Cash.Proof.aj ℝ q6 q59 q65)
                                            have q68 := fun (q63 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q67 q63
                                            let q70 := Cash.Proof.node q45 q43
                                            have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q44) (@Eq.refl Bool true)
                                            have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q41) (@Eq.refl Bool true)
                                            have q73 := @Cash.Proof.mulL ℝ _ q45 q43 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q59 q65 (Cash.Proof.node q59 q65) q71 q72 (@Cash.Proof.aj ℝ q6 q59 q65)
                                            have q74 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q35 q46) q73
                                            have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q44) rfl
                                            have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q41) rfl
                                            have q77 := @Cash.Proof.mulL ℝ _ q59 q65 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q45 q43 q70 q75 q76 (@Cash.Proof.aj ℝ q6 q45 q43)
                                            have q78 := @Cash.Proof.heqMul ℝ _ (Cash.Proof.node q59 q65) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q70 q74 q77
                                            have q79 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q80 := Cash.Proof.both _ _ _ _ _ _ _ q79 q64 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                            have q82 := fun (q69 : Cash.Proof.Holds Cash.Proof.Kind.gt q70) => have q81 := (Cash.Proof.hadd _ _ _ _ _ q69 (Cash.Proof.heqMul _ _ _ q78 q73) q80 :); (Cash.Proof.hfalse q81 :)
                                            have q85 := fun (q1 : ¬q2 = q3) => have q83 := (Or.resolve_left (Or.imp q62 q68 (Cash.Proof.neCases _ _ _ q1)) q82 :); have q84 := (Cash.Proof.hadd _ _ _ _ _
                                              (Cash.Proof.heqMul _ _ _ q35 q46) q83 q80 :); (Cash.Proof.hfalse q84 :)
                                            exact Classical.byContradiction q85)]
    rw [← norm_eq_zero, UnitAddCircle.norm_eq, round_intCast, sub_self, abs_zero]
  obtain ⟨ψ,hψ⟩ := extend_character f χ kernel
  exact ⟨_,local_admits ψ,by simpa [← hψ, f] using sep⟩


structure Air (K : Type) [Field K] where
  L : Type
  [field : Field L]
  σ : K →+* L
  v : AbsoluteValue L ℝ
  na : Bool
  nat : na = true → ∀ n : ℕ, v n ≤ 1
  arch : na = false → ∀ n : ℕ, v n = n
  test : ∃ χ : L →+ UnitAddCircle, Admits v χ 0 ∧ 1/8 < ‖χ 1‖

attribute [instance] Air.field

def warm : Place K → Air K
  | .arch σ =>
    { L := ℂ
      σ := σ
      v := NormedField.toAbsoluteValue ℂ
      na := false
      nat := by simp
      arch := fun _ n => Complex.norm_natCast n
      test := ⟨fourier (1/3), by
        intro z
        change ‖res (1/3 * z.re)‖ ≤ exp 0 * ‖z‖
        rw [Real.exp_zero]
        exact (norm_res _).trans (by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                      let q3 := 1 / 3 * z.re
                                      let q4 := |q3|
                                      let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have q7 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                      have q8 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 3) q7
                                      have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                      have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q8 q9
                                      let q11 := Cash.Proof.pre z.re 1 Cash.Proof.eps
                                      have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsL ℝ q6 q11) rfl
                                      have q13 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 1 3) q10) (@Cash.Proof.normAtom ℝ q6 z.re) q12
                                      let q14 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                      have q15 := @Cash.Proof.cLeaf ℝ q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q15
                                      let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                      have q18 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 2⟩ q11) q17
                                      have q20 := fun (q5 : |q3| = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q16 q18) q5
                                      have q22 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                                      have q23 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 2⟩ q11) q17
                                      have q24 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q13 q22) q16 q23
                                      have q26 := fun (q21 : |q3| = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q24 q21
                                      have q27 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
                                      have q29 := And.left (And.right (@Cash.Rules.abs_rule ℝ q6 z.re))
                                      have q30 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 z.re) q30
                                      have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|z.re|)) q31 (@Cash.Proof.aj ℝ _ _ _)
                                      have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q29
                                      let q34 := Cash.Proof.pre |z.re| 1 Cash.Proof.eps
                                      have q35 := @Cash.Proof.cLeaf ℝ q6 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (|z.re|)) q35
                                      let q37 := Cash.Proof.pre ‖z‖ 1 Cash.Proof.eps
                                      let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
                                      have q39 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) q38
                                      have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ‖z‖) q36 q39
                                      have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 (Complex.abs_re_le_norm z)
                                      have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q6 q34) rfl
                                      have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q37) rfl
                                      have q44 := Cash.Proof.mulL _ _ _ _ _ _ q42 q43 (@Cash.Proof.aj ℝ _ _ _)
                                      have q45 := Cash.Proof.hmul _ _ _ _ _ q41 (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) q44
                                      have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q37) rfl
                                      have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (@Cash.Proof.normAtom ℝ q6 ‖z‖) q46
                                      have q48 := @Cash.Proof.cLeaf ℝ q6 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (Cash.Proof.normNeg _ _ _ q47 q48) (@Cash.Proof.aj ℝ _ _ _)
                                      have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q14) (@Eq.refl Bool true)
                                      have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q6 q37) rfl
                                      let q53 := Cash.Proof.leaf ⟨3, 0, 0⟩ q14
                                      have q54 := @Cash.Proof.aj ℝ q6 q53 (Cash.Proof.leaf ⟨0, 3, 0⟩ q37)
                                      have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q6 q14) rfl
                                      have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q11) rfl
                                      let q59 := Cash.Proof.leaf ⟨0, 3, 0⟩ q14
                                      have q60 := @Cash.Proof.aj ℝ q6 q59 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                                      have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|z.re|)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                        (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q6 z.re))
                                      have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q34) rfl
                                      have q64 := Cash.Proof.hmul _ _ _ _ _ q62 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q63
                                      have q66 := @Cash.Proof.aj ℝ q6 q38 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                                      have q67 := @Cash.Proof.aLeaf ℝ q6 q34 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q68 := @Cash.Proof.cLeaf ℝ q6 q14 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                      let q69 := Cash.Proof.leaf ⟨2, 0, 0⟩ q34
                                      have q70 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 3, 0⟩ q34) q53 q69 q59 q38 Cash.Proof.z q38 q67 q68 (@Cash.Proof.azr ℝ q6 q38)
                                      have q75 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 z.re))
                                      have q76 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|z.re|)) (Cash.Proof.normNeg _ _ _ q31 q76) (@Cash.Proof.aj ℝ _ _ _)
                                      have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q77 (And.left q75)
                                      have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q11) rfl
                                      have q80 := @Cash.Proof.aj ℝ q6 q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                      have q82 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q69 q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                      have q83 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q59 q69) q82
                                      have q88 := fun (q1 : ¬q4 ≤ 1 * ‖z‖) => have q50 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q49 (Cash.Proof.negLE _ _ _ q1) :); have q55 := (Cash.Proof.hmul _ _ _ _ _ q50 (@Cash.Proof.hpos ℝ q6
                                        (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q51 q52 q54) :); have q56 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q45 q55 (@Cash.Proof.both ℝ _ _ _ q53 _ _ _ _
                                        (@Cash.Proof.aj ℝ _ _ q53) (@Cash.Proof.cLeaf ℝ _ q37 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q73 := (fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q17
                                        (Cash.Proof.leaf ⟨1, 0, 2⟩ q11))) => have q61 := (Cash.Proof.heqMul _ _ _ q28 (Cash.Proof.mulL _ _ _ _ _ _ q57 q58 q60) :); have q65 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q61 q64
                                        (@Cash.Proof.left0 ℝ _ q59 _ _ _ _ (@Cash.Proof.ajs ℝ _ q59 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q71 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q56 q65
                                        (Cash.Proof.right0 _ _ _ _ _ q70 q66) :); have q72 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q71 (@Cash.Proof.both ℝ _ _ _ q38 _ _ _ _ q35 (@Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true))
                                        (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q72 :) :); have q87 := (fun (q74 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q17 (Cash.Proof.leaf ⟨0, 1, 2⟩ q11))) =>
                                        have q81 := (Cash.Proof.heqMul _ _ _ q74 (Cash.Proof.mulL _ _ _ _ _ _ q57 q79 q80) :); have q84 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q81 q64 q83 :);
                                        have q85 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q56 q84 (@Cash.Proof.right0 ℝ _ _ _ _ q38 _ q70 (@Cash.Proof.aj ℝ _ q38 _)) :);
                                        have q86 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q78 q85 (@Cash.Proof.both ℝ _ _ _ q38 _ _ _ _ q35 q30 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q86 :) :);
                                        (Or.elim (Or.imp q20 q26 (And.right q27)) q73 q87 :)
                                      exact Classical.byContradiction q88)), fourier_test⟩ }
  | .fin e =>
    { L := Cp e.1
      σ := e.2
      v := cpAbsoluteValue e.1
      na := true
      nat := fun _ => cpAbsoluteValue_nat_le_one e.1
      arch := by simp
      test := local_test _ }

variable [NumberField K]


def arch0 (K : Type) [Field K] [NumberField K] : Arch K := Classical.ofNonempty

def cold (K : Type) [Field K] [NumberField K] : Air K where
  L := ℂ
  σ := arch0 K
  v := OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ
  na := true
  nat := by
    intro _ n
    rcases eq_or_ne n 0 with rfl|h <;> simp [OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV, *]
  arch := by simp
  test := ⟨_,admits_trivial _,fourier_test⟩

private def ia : Arch K ↪ Place K := ⟨_, fun _ _ => Place.arch.inj⟩
private def ip : FinPlace K ↪ Place K := ⟨_, fun _ _ => Place.fin.inj⟩

@[no_expose] def spots (s : Finset (FinPlace K)) : Finset (Place K) :=
  Finset.disjUnion (Finset.univ.map ia) (s.map ip) (by simp [Finset.disjoint_left,ia,ip])

lemma sum_spots {G : Type*} [AddCommMonoid G] (s : Finset (FinPlace K)) (f : Place K → G) :
    ∑ w ∈ spots s, f w = (∑ σ, f (.arch σ)) + ∑ v ∈ s, f (.fin v) := by
  rw [spots, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]; rfl

@[simp] lemma spots_arch (s : Finset (FinPlace K)) (σ : Arch K) : .arch σ ∈ spots s := by
  simp [spots,ia]
@[simp] lemma spots_fin (s : Finset (FinPlace K)) (v : FinPlace K) :
    .fin v ∈ spots s ↔ v ∈ s := by simp [spots,ia,ip]

lemma spots_ne (s : Finset (FinPlace K)) : (spots s).Nonempty := ⟨_,spots_arch s (arch0 K)⟩


lemma spots_log_nonneg (s : Finset (FinPlace K)) (x : 𝓞 K) :
    0 ≤ ∑ w ∈ spots s, log (w.abs x) := by
  classical
  let f (w : Place K) := log (w.abs x)
  have hf : (Function.support f).Finite := cofinite_log _
  let t := spots s ∪ hf.toFinset
  have e : ∑ w ∈ t, f w = 0 :=
    (finsum_eq_sum_of_support_subset f fun _ h => Finset.mem_union_right _
      (hf.mem_toFinset.mpr h)).symm.trans (finsum_log _)
  have hh : ∑ w ∈ t \ spots s, f w ≤ 0 := by
    apply Finset.sum_nonpos
    rintro (σ|v) h
    · simp at h
    exact Real.log_nonpos ((Place.fin v).abs.nonneg _) (finEmb_norm_le_one v.2 x)
  rw [Finset.sum_sdiff_eq_sub (show spots s ⊆ t from Finset.subset_union_left),e] at hh
  exact sub_nonpos.mp hh

def gap (K : Type) [Field K] [NumberField K] : ℝ :=
  16 ^ finrank ℝ (Arch K → ℂ)

private def assemble (a : Arch K → ℂ →+ UnitAddCircle)
    (b : ∀ v : FinPlace K, Cp v.1 →+ UnitAddCircle) :
    ∀ w : Place K, (warm w).L →+ UnitAddCircle
  | .arch σ => a σ
  | .fin e => b e

/-- Character decomposition for any tuple of budgets of sufficiently large sum. -/
lemma decompose (s : Finset (FinPlace K)) (β : Place K → ℝ)
    (hb : ∑ _ ∈ spots s, log (gap K) ≤ ∑ w ∈ spots s, β w)
    (χ : 𝓞 K →+ UnitAddCircle) :
    ∃ ψ : ∀ w : Place K, (warm w).L →+ UnitAddCircle,
      (∀ w ∈ spots s, Admits (warm w).v (ψ w) (β w)) ∧
      ∀ x, ∑ w ∈ spots s, ψ w ((warm w).σ (x:𝓞 K)) = χ x := by
  classical
  let D (σ : Arch K) := AddMonoidHom.mulLeft (exp (β (.arch σ)) : ℂ)
  let inc := (algebraMap (𝓞 K) K).toAddMonoidHom
  let F : 𝓞 K →+ (Arch K → ℂ) :=
    .pi fun σ => (D σ).comp (σ.toAddMonoidHom.comp inc)
  let loc (v : s) := localMap v.val.1 (β (.fin v))
  let G := AddMonoidHom.pi fun v => (loc v).comp (v.val.2.toAddMonoidHom.comp inc)

  have sep (x : 𝓞 K) (hx : G x = 0) (hx' : ‖F x‖ < gap K) : x = 0 := by
    by_contra ne
    have hg : 1 ≤ gap K := one_le_pow₀ (by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                                            let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                            have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 16) q4
                                            have q6 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 15, 0⟩) rfl
                                            have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                                            have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15, 0, 0⟩) (⟨15, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                            have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨15, 0, 0⟩) rfl) q9
                                            have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 15, 0⟩) (⟨15, 0, 0⟩) rfl
                                            have q13 := fun (q1 : @Not (@LE.le ℝ _ 1 16)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :);
                                              have q12 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q10 q11 :); (Cash.Proof.hfalse q12 :)
                                            exact Classical.byContradiction q13))
    have : (∑ w ∈ spots s, (log (w.abs x) + β w)) < ∑ _ ∈ spots s, log (gap K) := by
      apply Finset.sum_lt_sum_of_nonempty (spots_ne s)
      intro w hw
      rw [add_comm, ← Real.exp_lt_exp, Real.exp_add, Real.exp_log (by (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1 qi2
                                                                       let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                       let q3 := Cash.Proof.pre (gap K) 1 Cash.Proof.eps
                                                                       have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (gap K)) q4
                                                                       have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                                                       have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                                                                       have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q9
                                                                       have q11 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                       have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (gap K)) q10 q11
                                                                       have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 hg
                                                                       have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                                                       have q15 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q13 (Cash.Proof.right0 _ _ _ _ _ q9 q14)
                                                                       have q16 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q18 := fun (q1 : ¬0 < gap K) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                                                         have q17 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q15 q16 :); (Cash.Proof.hfalse q17 :)
                                                                       exact Classical.byContradiction q18) : 0 < gap K),
        Real.exp_log (show 0 < w.abs (x:K) from w.abs.pos (fun h => ne (Subtype.ext h)))]
      cases w with
      | arch σ =>
        have := (norm_le_pi_norm (F x) σ).trans_lt hx'
        change ‖(exp (β (.arch σ)) : ℂ) * σ x‖ < gap K at this
        rwa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at this
      | fin v =>
        have := (local_zero _ (β (.fin v)) (v.2 x)).mp
          (congrFun hx ⟨v,(spots_fin ..).mp hw⟩)
        rw [Real.exp_neg] at this
        rw [Place.fin_abs]
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 qi2
         let q2 := exp (β (Place.fin v))
         have q3 := primeFact v.fst
         have q4 := FinEmb._proof_1 v.fst
         have q5 := FinEmb._proof_2 v.fst
         have q6 := FinEmb._proof_3 v.fst
         let q7 := ‖DFunLike.coe v.snd (RingOfIntegers.val x)‖
         let q8 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         have q9 := @Cash.Proof.certify _ q8 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
           (@Cash.Proof.azr ℝ _ _)) (Real.exp_pos (β (Place.fin v)))
         let q10 := Cash.Proof.pre q7 1 Cash.Proof.eps
         have q11 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q7) q11
         let q13 := Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps
         have q14 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
         have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (q2⁻¹)) q12 q14
         have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 this
         have q17 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q10 q10 1 (@Cash.Proof.epsL ℝ q8 q10)
         have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 (@Eq.refl Bool true)
         have q19 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q13)
         have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
         let q21 := Cash.Proof.pre q2 1 q10
         let q22 := Cash.Proof.pre q2 1 q13
         have q23 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)
         have q24 := Cash.Proof.hmul _ _ _ _ _ q9 q16 (Cash.Proof.mulR _ _ _ _ _ _ q18 q20 q23)
         have q25 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (gap K) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (gap K)) q25
         have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
         let q28 := Cash.Proof.pre q2 1 Cash.Proof.eps
         let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
         have q30 := @Cash.Proof.normMul ℝ _ q2 q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q29 (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 q7) q27
         have q31 := @Cash.Proof.aj ℝ q8 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (gap K) 1 Cash.Proof.eps))
         have q34 := @Cash.Proof.cLeaf ℝ q8 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q34
         let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
         have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q35 (@Cash.Proof.azl ℝ q8 q36)
         have q39 := fun (q33 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q37 q33
         have q41 := @Cash.Proof.cLeaf ℝ q8 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 (q2⁻¹))) q20
         have q43 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
         have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q42 q41) q43
         have q46 := fun (q40 : q2 * q2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q44 q40
         have q47 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q2))
         have q50 := fun (q48 : Cash.Proof.Holds Cash.Proof.Kind.eq q36) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q36 _ _ q48 q9 (@Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true)))
         have q51 := Or.resolve_left (Or.imp q39 q46 (And.right (And.right q47))) q50
         have q52 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q8) q52
         have q54 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (gap K) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
         have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (gap K)) q53 q54
         have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 hg
         have q57 := Cash.Proof.hadd _ _ _ _ _ q51 q56 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q52 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
         have q60 := fun (q1 : ¬q2 * q7 < gap K) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q30 q26 q31) (Cash.Proof.negLT _ _ _ q1) :);
           have q58 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q32 q57 (@Cash.Proof.left1 ℝ _ q29 _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
           (@Cash.Proof.aj ℝ _ q29 _)) :); have q59 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q24 q58 (@Cash.Proof.both ℝ _ _ _ q29 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q21 _ _ (@Eq.refl Bool true)) q41
           (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q59 :)
         exact Classical.byContradiction q60)

    rw [Finset.sum_add_distrib] at this
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (@spots_log_nonneg _ _ qi2 s x)
     have q4 := @Cash.Proof.normAtom ℝ q2 (∑ x ∈ spots s, log (gap K))
     have q5 := @Cash.Proof.normAtom ℝ q2 (∑ w ∈ spots s, log (DFunLike.coe (Place.abs w) (RingOfIntegers.val x)))
     have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (∑ w ∈ spots s, log (DFunLike.coe (Place.abs w) (RingOfIntegers.val x))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
       (∑ x ∈ spots s, β x) 1 Cash.Proof.eps))
     have q7 := Cash.Proof.normAdd _ _ _ _ _ q5 (@Cash.Proof.normAtom ℝ q2 (∑ x ∈ spots s, β x)) q6
     have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (∑ x ∈ spots s, β x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (∑ w ∈ spots s, log (DFunLike.coe (Place.abs w) (RingOfIntegers.val x))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (∑ x ∈ spots s, log (gap K)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (∑ x ∈ spots s, β x) 1 Cash.Proof.eps))
     have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (∑ x ∈ spots s, log (gap K)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (∑ x ∈ spots s, β x) 1 Cash.Proof.eps)))
       (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (∑ w ∈ spots s, log (DFunLike.coe (Place.abs w) (RingOfIntegers.val x))) 1 Cash.Proof.eps))
     have q13 := Cash.Proof.normSub _ _ _ _ _ q4 (Cash.Proof.normNeg _ _ _ q7 q10) (Cash.Proof.right0 _ _ _ _ _ q11 q12)
     have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 this
     have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (∑ x ∈ spots s, log (gap K)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (∑ x ∈ spots s, β x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (∑ x ∈ spots s, log (gap K)) 1 Cash.Proof.eps))
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (∑ x ∈ spots s, β x)) (Cash.Proof.normNeg _ _ _ q4 q15) q16
     have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 hb
     have q19 := Cash.Proof.hadd _ _ _ _ _ q14 q18 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q15 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _))
     have q20 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q3 q19 q9
     exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q20))

  let i := G.ker.subtype
  obtain ⟨u,hu,bu⟩ := extend_spaced _ le_rfl (F.comp i) (χ.comp i) (fun a h => by
    have : a = 0 := Subtype.ext (sep a a.property h)
    simp [this])
  obtain ⟨v,hv⟩ := extend_character G (χ - u.comp F)
    (fun x hx => sub_eq_zero.mpr (hu ⟨x,hx⟩).symm)

  let a σ := u.comp ((AddMonoidHom.single (fun _ => ℂ) σ).comp (D σ))
  let b (e : s) :=
    (v.comp (AddMonoidHom.single
      (fun i : s => LocalCode i.val.1 (β (.fin i))) e)).comp (loc e)
  let ψ := assemble a (fun e => if h : e ∈ s then b ⟨e,h⟩ else 0)
  refine ⟨ψ, ?_, fun x => ?_⟩
  · rintro (σ|e) h
    · intro z; change ℂ at z
      apply (bu (Pi.single σ (D σ z))).trans
      rw [Pi.norm_single]
      change ‖(exp (β (.arch σ)) : ℂ) * (z:ℂ)‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact le_rfl
    dsimp only [ψ,assemble]
    rw [dif_pos ((spots_fin ..).mp h)]
    apply local_admits

  rw [sum_spots, ← s.sum_attach]

  refine Eq.trans ?_ (show u (F x) + v (G x) = χ x from add_eq_of_eq_sub' (hv x))
  congr 1
  · rw [← Finset.univ_sum_single (F x), map_sum]; rfl
  rw [← Finset.univ_sum_single (G x), map_sum]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only [ψ,assemble]
  rw [dif_pos e.property]
  rfl

end OAI.NumberTheory.RankCircuits.PF
