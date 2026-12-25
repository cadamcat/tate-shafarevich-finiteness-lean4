-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.MaxRange
public import OAI.NumberTheory.RankCircuits.Flags.Hinge
public import OAI.NumberTheory.RankCircuits.Flags.Covered

namespace OAI.NumberTheory.RankCircuits
open NSA

public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace NSA.Scale
variable {g : Scale}

theorem covered_Icc {I : Obj} (a b : I → g.R) (la : Legal a) (lb : Legal b)
    (h : ∀ i, a i ≤ b i) :
    Covered (fun i => Set.Icc (a i) (b i)) := by
  refine Covered.of_token MeshIndex inferInstance (fun i j => ⟨_,probeMesh_bounds (h i) j⟩)
    (by exact fun I_1 => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => @plot_subtype_mk J_1 (fun i => R g) (Space.witness (internalSpace Dyn)) (fun i => instLawRWitnessInternalSpaceDyn g) (fun i x_2 => x_2 ∈ Set.Icc (a (x
          (ieval r i))) (b (x (ieval r i)))) (fun i => probeMesh (a (x (ieval r i))) (b (x (ieval r i))) (x_1 i)) (fun i => probeMesh_bounds (h (x (ieval r i))) (x_1 i)) (Plot.app (Plot.app (Plot.app (legal_probeMesh J_1) (Plot.app (la J_1)
      (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (lb J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›)) ?_
  rintro i ⟨x,l,u⟩
  obtain ⟨j,e⟩ := probeMesh_surject l u
  exact ⟨j,Subtype.ext e⟩

/-- Mean value principle via lower left slope. -/
theorem mean_value {a b : g.R} (hab : a ≤ b) (f : g.R → g.R) (hf : Legal f)
    (h : ∀ x, a < x → x ≤ b → ∀ δ, 0 < δ →
      ∃ y, a ≤ y ∧ y < x ∧ f x ≤ f y + δ*(x-y)) : f b ≤ f a := by
  rcases hab.eq_or_lt with e|e
  · rw [e]
  by_contra! g₁
  let δ := (f b - f a)/(b-a) / 4
  have pos : 0 < δ := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @instIsStrictOrderedRingR g
                          let q3 : (Cash.Proof.Setup (R g)) := { f := instFieldR, o := instLinearOrderR, h := q2 }
                          let q4 := b - a
                          have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                          have q6 := @Cash.Rules.div_rule (R g) q3 ((f b - f a) / q4) 4
                          have q7 := @Cash.Proof.epsL (R g) q3 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)
                          have q8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (f a) _ _ _ 1 q7) rfl
                          have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (f b) _ _ _ 1 q7) rfl
                          have q10 := @Cash.Proof.ajs (R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (f a) 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (f b) 1
                            (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)))
                          have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                            (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAtom (R g) q3 (q4⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q8 q9 q10)
                          have q12 := Eq.trans (@Cash.Rules.div_rule (R g) q3 (f b - f a) q4) q11
                          have q13 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (R g) q3 Cash.Proof.eps) rfl
                          have q14 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (R g) q3 4) q13
                          have q15 := @Cash.Proof.epsR (R g) q3 (Cash.Proof.pre (f b) 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps))
                          have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q15 (@Eq.refl Bool true)
                          have q17 := @Cash.Proof.epsR (R g) q3 (Cash.Proof.pre (f a) 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps))
                          have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q17 (@Eq.refl Bool true)
                          have q19 := @Cash.Proof.aj (R g) q3 (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (f b) 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (f a) 1
                            (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)))
                          have q20 := Cash.Proof.normMul _ _ _ _ _ q12 q14 (Cash.Proof.mulL _ _ _ _ _ _ q16 q18 q19)
                          have q21 := @Cash.Proof.cLeaf (R g) q3 (Cash.Proof.pre (f b) 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                          have q22 := @Cash.Proof.cLeaf (R g) q3 (Cash.Proof.pre (f a) 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                          have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl (R g) q3 Cash.Proof.z)
                          have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (R g) q3) (Cash.Proof.normNeg _ _ _ (Eq.trans q6 q20) q23) (@Cash.Proof.azl _ _ _)
                          have q26 := @Cash.Proof.cLeaf (R g) q3 (Cash.Proof.pre (f a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (R g) q3 (f a)) q26
                          have q28 := @Cash.Proof.ajs (R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (f b) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (f a) 1 Cash.Proof.eps))
                          have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (R g) q3 (f b)) q27 q28
                          have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 g₁
                          have q33 := fun (q31 : 0 < q4⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (R g) q3 (q4⁻¹)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero
                            (R g) q3) (@Cash.Proof.azl (R g) q3 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q31
                          have q35 := @Cash.Proof.cLeaf (R g) q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q36 := @Cash.Proof.cLeaf (R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl (R g) q3 Cash.Proof.z)
                          have q38 := @Cash.Proof.cLeaf (R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (R g) q3 a) q38
                          have q40 := @Cash.Proof.aj (R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                          have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (R g) q3 b) q39 q40
                          have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (R g) q3) (Cash.Proof.normNeg _ _ _ q41 q37) (@Cash.Proof.azl _ _ _)
                          have q44 := fun (q34 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 q34
                          have q45 := And.right (And.right (@Cash.Rules.inv_rule (R g) q3 q4))
                          have q47 := @Cash.Proof.cLeaf (R g) q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q48 := Cash.Proof.both _ _ _ _ _ _ _ q47 q38 (@Cash.Proof.azl (R g) q3 Cash.Proof.z)
                          have q49 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 e
                          have q51 := fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)))) =>
                            Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q46 q49 q48)
                          have q52 := Or.resolve_right (Or.imp q33 q44 (And.left q45)) q51
                          have q53 := Cash.Proof.hmul _ _ _ _ _ q30 q52 (Cash.Proof.mulL _ _ _ _ _ _ q8 q9 q10)
                          have q54 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q53 (@Cash.Proof.hpos (R g) q3 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q16 q18 q19)
                          have q56 := fun (q1 : ¬0 < δ) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (Cash.Proof.negLT _ _ _ q1) :); have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q54
                            (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (R g) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q55 :)
                          exact Classical.byContradiction q56)
  let v x := f x - 2*δ*x
  have vb : v a < v b := by (set_option backward.isDefEq.respectTransparency false in
                             let q3 := b - a
                             have q4 := @instIsStrictOrderedRingR g
                             let q5 : (Cash.Proof.Setup (R g)) := { f := instFieldR, o := instLinearOrderR, h := q4 }
                             have q6 := @Cash.Proof.cLeaf (R g) q5 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q7 := @Cash.Proof.cLeaf (R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q8 := Cash.Proof.both _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.azl (R g) q5 Cash.Proof.z)
                             have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ b a _ _ _ (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.normNeg _ _ a _ _ (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                               (@Cash.Proof.aj _ _ _ _)) q8
                             have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (R g) q5) q9 (@Cash.Proof.azl _ _ _)
                             have q12 := fun (q2 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q2
                             let q14 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
                             have q15 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (R g) q5 q14)
                             have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                             have q17 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (R g) q5 q14)
                             have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                             let q19 := Cash.Proof.pre b 1 q14
                             let q20 := Cash.Proof.pre a 1 q14
                             have q21 := @Cash.Proof.ajs (R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
                             have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ b a _ _ _ (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.normNeg _ _ a _ _ (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                               (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAtom (R g) q5 (q3⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q16 q18 q21)
                             have q23 := @Cash.Proof.cLeaf (R g) q5 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q24 := @Cash.Proof.cLeaf (R g) q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q25 := @Cash.Proof.both (R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) Cash.Proof.z Cash.Proof.z Cash.Proof.z q23 q24
                               (@Cash.Proof.azl (R g) q5 Cash.Proof.z)
                             have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (R g) q5) (Cash.Proof.normNeg _ _ _ q22 q25) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                             have q28 := fun (q13 : q3 * q3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q26 q13
                             have q29 := And.right (And.right (@Cash.Rules.inv_rule (R g) q5 q3))
                             have q31 := @Cash.Proof.cLeaf (R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (R g) q5 a) q31
                             have q33 := @Cash.Proof.aj (R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                             have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (R g) q5 b) q32 q33
                             have q35 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 e
                             have q36 := @Cash.Proof.cLeaf (R g) q5 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q37 := Cash.Proof.both _ _ _ _ _ _ _ q36 q31 (@Cash.Proof.azl (R g) q5 Cash.Proof.z)
                             have q39 := fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)))) =>
                               Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q30 q35 q37)
                             have q40 := Or.resolve_left (Or.imp q12 q28 (And.right (And.right q29))) q39
                             let q41 := Cash.Proof.pre (f a) 1 Cash.Proof.eps
                             have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (R g) q5 q41) rfl
                             have q43 := @Cash.Proof.preR (R g) _ (f a) q20 Cash.Proof.eps q20 1 (@Cash.Proof.epsR (R g) q5 q20)
                             have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 (@Eq.refl Bool true)
                             let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                             let q46 := Cash.Proof.pre (f a) 1 q20
                             let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                             have q48 := Cash.Proof.mulL _ _ _ _ _ _ q42 q44 (@Cash.Proof.ajs (R g) q5 q45 q47)
                             let q49 := Cash.Proof.pre (f b) 1 Cash.Proof.eps
                             have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (R g) q5 q49) rfl
                             have q51 := Cash.Proof.preR (f b) _ _ _ 1 (@Cash.Proof.epsR (R g) q5 q20)
                             have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q51 (@Eq.refl Bool true)
                             let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
                             let q54 := Cash.Proof.pre (f b) 1 q20
                             let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                             have q56 := Cash.Proof.mulL _ _ _ _ _ _ q50 q52 (@Cash.Proof.ajs (R g) q5 q53 q55)
                             have q57 := @Cash.Proof.aj (R g) q5 (Cash.Proof.node q47 q45) (Cash.Proof.node q55 q53)
                             have q58 := @Cash.Proof.preR (R g) _ (f a) q19 Cash.Proof.eps q19 1 (@Cash.Proof.epsR (R g) q5 q19)
                             have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q58 (@Eq.refl Bool true)
                             have q60 := Cash.Proof.preR (f b) _ _ _ 1 (@Cash.Proof.epsR (R g) q5 q19)
                             have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q60 (@Eq.refl Bool true)
                             let q62 := Cash.Proof.pre (f a) 1 q19
                             let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
                             let q64 := Cash.Proof.pre (f b) 1 q19
                             let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
                             have q66 := Cash.Proof.mulR _ _ _ _ _ _ q59 q61 (@Cash.Proof.ajs (R g) q5 q63 q65)
                             have q67 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q48 q56 q57) q66 (@Cash.Proof.both _ _ _ _ q65 q63 _ _ _ (@Cash.Proof.left1 _ _ q47 q45 q65 _ _ (@Cash.Proof.ajs _ _ q45 q65)
                               (@Cash.Proof.aj _ _ q47 _)) (@Cash.Proof.left0 _ _ q55 q53 q63 _ _ (@Cash.Proof.ajs _ _ q55 q63) (@Cash.Proof.aj _ _ _ q53)) (@Cash.Proof.aj _ _ _ _))
                             have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (R g) q5 q46) (@Eq.refl Bool true)
                             have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (R g) q5 q64) (@Eq.refl Bool true)
                             have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (R g) q5 q41) rfl
                             let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q64
                             let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
                             have q73 := Cash.Proof.mulL _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj (R g) q5 q71 q72)
                             have q74 := @Cash.Proof.aj (R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q46) (Cash.Proof.node q71 q72)
                             have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (R g) q5 q49) rfl
                             have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (R g) q5 q62) (@Eq.refl Bool true)
                             have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (R g) q5 q54) (@Eq.refl Bool true)
                             let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                             let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                             have q80 := Cash.Proof.mulL _ _ _ _ _ _ q76 q77 (@Cash.Proof.aj (R g) q5 q78 q79)
                             have q81 := @Cash.Proof.aj (R g) q5 (Cash.Proof.node q78 q79) (Cash.Proof.leaf ⟨1, 0, 0⟩ q49)
                             have q82 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q68 q73 q74) (Cash.Proof.mulL _ _ _ _ _ _ q80 q75 q81) (@Cash.Proof.aj _ _ _ _)
                             have q83 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q40 q67) q82
                             have q84 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                             have q85 := @Cash.Rules.div_rule (R g) q5 ((f b - f a) / q3) 4
                             have q86 := @Cash.Proof.cLeaf (R g) q5 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (R g) q5 (f a)) q86
                             have q88 := @Cash.Proof.ajs (R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q72
                             have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (R g) q5 (f b)) q87 q88
                             have q90 := Cash.Proof.preL (f a) _ _ _ 1 (@Cash.Proof.epsL (R g) q5 q14)
                             have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q90 rfl
                             have q92 := Cash.Proof.preL (f b) _ _ _ 1 (@Cash.Proof.epsL (R g) q5 q14)
                             have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                             let q94 := Cash.Proof.pre (f a) 1 q14
                             let q95 := Cash.Proof.pre (f b) 1 q14
                             have q96 := @Cash.Proof.ajs (R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q94) (Cash.Proof.leaf ⟨1, 0, 0⟩ q95)
                             have q97 := Cash.Proof.normMul _ _ _ _ _ q89 (@Cash.Proof.normAtom (R g) q5 (q3⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q91 q93 q96)
                             have q98 := Eq.trans (@Cash.Rules.div_rule (R g) q5 (f b - f a) q3) q97
                             have q99 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (R g) q5 Cash.Proof.eps) rfl
                             have q100 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (R g) q5 4) q99
                             have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR (R g) q5 q95) (@Eq.refl Bool true)
                             have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR (R g) q5 q94) (@Eq.refl Bool true)
                             have q103 := @Cash.Proof.aj (R g) q5 (Cash.Proof.leaf ⟨1, 0, 3⟩ q95) (Cash.Proof.leaf ⟨0, 1, 3⟩ q94)
                             have q104 := Cash.Proof.normMul _ _ _ _ _ q98 q100 (Cash.Proof.mulL _ _ _ _ _ _ q101 q102 q103)
                             have q105 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL (R g) q5 q95) (@Eq.refl Bool true)
                             have q106 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL (R g) q5 q94) (@Eq.refl Bool true)
                             have q107 := @Cash.Proof.aj (R g) q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q95) (Cash.Proof.leaf ⟨0, 1, 1⟩ q94)
                             have q108 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (R g) q5 2) (Eq.trans q85 q104) (Cash.Proof.mulR _ _ _ _ _ _ q105 q106 q107)
                             have q109 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR (R g) q5 q14)
                             have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (f b) _ _ _ 1 q109) (@Eq.refl Bool true)
                             have q111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL (f a) _ _ _ 1 q109) (@Eq.refl Bool true)
                             have q112 := @Cash.Proof.ajs (R g) q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q54) (Cash.Proof.leaf ⟨0, 1, 1⟩ q46)
                             have q113 := Cash.Proof.normMul _ _ _ _ _ q108 (@Cash.Proof.normAtom (R g) q5 a) (Cash.Proof.mulL _ _ _ _ _ _ q110 q111 q112)
                             have q114 := @Cash.Proof.cLeaf (R g) q5 q46 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                             have q115 := @Cash.Proof.cLeaf (R g) q5 q54 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                             have q116 := @Cash.Proof.both (R g) _ (Cash.Proof.leaf ⟨0, 1, 1⟩ q46) (Cash.Proof.leaf ⟨1, 0, 1⟩ q54) (Cash.Proof.leaf ⟨1, 0, 1⟩ q46) (Cash.Proof.leaf
                               ⟨0, 1, 1⟩ q54) Cash.Proof.z Cash.Proof.z Cash.Proof.z q114 q115 (@Cash.Proof.azl (R g) q5 Cash.Proof.z)
                             have q117 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (R g) q5 (f a)) (Cash.Proof.normNeg _ _ _ q113 q116) (@Cash.Proof.right0 _ _ _ _ q45 _ _ (@Cash.Proof.ajs _ _ q45 _) (@Cash.Proof.aj _ _ _ _))
                             have q118 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR (R g) q5 q14)
                             have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (f b) _ _ _ 1 q118) (@Eq.refl Bool true)
                             have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL (f a) _ _ _ 1 q118) (@Eq.refl Bool true)
                             have q121 := @Cash.Proof.aj (R g) q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q64) (Cash.Proof.leaf ⟨0, 1, 1⟩ q62)
                             have q122 := Cash.Proof.normMul _ _ _ _ _ q108 (@Cash.Proof.normAtom (R g) q5 b) (Cash.Proof.mulL _ _ _ _ _ _ q119 q120 q121)
                             have q123 := @Cash.Proof.cLeaf (R g) q5 q64 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                             have q124 := @Cash.Proof.cLeaf (R g) q5 q62 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                             have q125 := @Cash.Proof.both (R g) _ (Cash.Proof.leaf ⟨1, 0, 1⟩ q64) (Cash.Proof.leaf ⟨0, 1, 1⟩ q62) (Cash.Proof.leaf ⟨0, 1, 1⟩ q64) (Cash.Proof.leaf
                               ⟨1, 0, 1⟩ q62) Cash.Proof.z Cash.Proof.z Cash.Proof.z q123 q124 (@Cash.Proof.azl (R g) q5 Cash.Proof.z)
                             have q126 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (R g) q5 (f b)) (Cash.Proof.normNeg _ _ _ q122 q125) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                             have q127 := @Cash.Proof.cLeaf (R g) q5 q64 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                             have q128 := @Cash.Proof.cLeaf (R g) q5 q62 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                             have q129 := @Cash.Proof.cLeaf (R g) q5 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q130 := @Cash.Proof.both (R g) _ (Cash.Proof.leaf ⟨1, 0, 1⟩ q62) (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) (Cash.Proof.leaf ⟨0, 1, 1⟩ q62) q53 Cash.Proof.z Cash.Proof.z Cash.Proof.z q128 q129 (@Cash.Proof.azl
                               (R g) q5 Cash.Proof.z)
                             have q131 := Cash.Proof.both _ _ _ _ _ _ _ q127 q130 (@Cash.Proof.azl (R g) q5 Cash.Proof.z)
                             have q132 := Cash.Proof.normSub _ _ _ _ _ q117 (Cash.Proof.normNeg _ _ _ q126 q131) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ q45 _ _ _ (@Cash.Proof.ajs _ _ q45 _) (@Cash.Proof.aj _ _ _ _))
                               (@Cash.Proof.right0 _ _ _ q53 _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ q53)) (@Cash.Proof.aj _ _ _ _))
                             have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (R g) q5 q46) rfl
                             have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (R g) q5 q64) rfl
                             have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (R g) q5 q41) rfl
                             have q137 := @Cash.Proof.aj (R g) q5 q65 (Cash.Proof.leaf ⟨2, 0, 0⟩ q41)
                             let q138 := Cash.Proof.node q65 (Cash.Proof.leaf ⟨2, 0, 0⟩ q41)
                             have q139 := @Cash.Proof.mulL (R g) _ (Cash.Proof.leaf ⟨1, 0, 1⟩ q64) q45 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q65 (Cash.Proof.leaf ⟨2, 0, 0⟩ q41) q138 q135 q136 q137
                             have q140 := Cash.Proof.mulL _ _ _ _ _ _ q134 q139 (@Cash.Proof.aj (R g) q5 q47 q138)
                             have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (R g) q5 q49) rfl
                             have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (R g) q5 q62) rfl
                             have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (R g) q5 q54) rfl
                             let q144 := Cash.Proof.node q63 q55
                             have q145 := @Cash.Proof.mulL (R g) _ (Cash.Proof.leaf ⟨0, 1, 1⟩ q62) (Cash.Proof.leaf ⟨0, 1, 1⟩ q54) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q63 q55 q144 q142 q143 (@Cash.Proof.aj (R g) q5 q63 q55)
                             have q146 := @Cash.Proof.aj (R g) q5 q144 (Cash.Proof.leaf ⟨0, 2, 0⟩ q49)
                             have q147 := @Cash.Proof.aj (R g) q5 (Cash.Proof.node q47 q138) (Cash.Proof.node q144 (Cash.Proof.leaf ⟨0, 2, 0⟩ q49))
                             have q148 := Cash.Proof.mulL _ _ _ _ _ _ q140 (Cash.Proof.mulL _ _ _ _ _ _ q145 q141 q146) q147
                             have q150 := @Cash.Proof.aLeaf (R g) q5 q41 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q151 := Cash.Proof.node q65 q45
                             have q152 := @Cash.Proof.left1 (R g) _ q65 (Cash.Proof.leaf ⟨2, 0, 0⟩ q41) q72 q45 q151 q150 (@Cash.Proof.aj (R g) q5 q65 q45)
                             have q153 := Cash.Proof.left1 _ _ _ _ _ q152 (@Cash.Proof.aj (R g) q5 q47 q151)
                             have q154 := @Cash.Proof.aLeaf (R g) q5 q49 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q155 := @Cash.Proof.left1 (R g) _ q144 (Cash.Proof.leaf ⟨0, 2, 0⟩ q49) (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q53 (Cash.Proof.node q144 q53) q154 (@Cash.Proof.aj (R g) q5 q144 q53)
                             have q156 := @Cash.Proof.aj (R g) q5 (Cash.Proof.node q47 q151) (Cash.Proof.node q144 q53)
                             have q157 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q89 g₁
                             have q159 := @Cash.Proof.cLeaf (R g) q5 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q160 := @Cash.Proof.cLeaf (R g) q5 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q161 := @Cash.Proof.cLeaf (R g) q5 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q162 := @Cash.Proof.both (R g) _ q71 q72 q65 q45 Cash.Proof.z Cash.Proof.z Cash.Proof.z q160 q161 (@Cash.Proof.azl (R g) q5 Cash.Proof.z)
                             have q163 := @Cash.Proof.both (R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q46) (Cash.Proof.node q71 q72) q47 q151 Cash.Proof.z Cash.Proof.z Cash.Proof.z q159 q162 (@Cash.Proof.azl (R g) q5 Cash.Proof.z)
                             have q164 := @Cash.Proof.cLeaf (R g) q5 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q165 := @Cash.Proof.cLeaf (R g) q5 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q166 := @Cash.Proof.both (R g) _ q78 q79 q63 q55 Cash.Proof.z Cash.Proof.z Cash.Proof.z q164 q165 (@Cash.Proof.azl (R g) q5 Cash.Proof.z)
                             have q167 := @Cash.Proof.both (R g) _ (Cash.Proof.node q78 q79) (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q144 q53 Cash.Proof.z Cash.Proof.z Cash.Proof.z q166 q129 (@Cash.Proof.azl (R g) q5 Cash.Proof.z)
                             have q168 := Cash.Proof.both _ _ _ _ _ _ _ q163 q167 (@Cash.Proof.azl (R g) q5 Cash.Proof.z)
                             have q170 := fun (q1 : ¬v a < v b) => have q133 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q132 (Cash.Proof.negLT _ _ _ q1) :); have q149 := (Cash.Proof.hmul _ _ _ _ _ q133 (@Cash.Proof.hpos (R g) q5
                               (⟨2, 0, 0⟩) rfl) q148 :); have q158 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q149 q157 (Cash.Proof.both _ _ _ _ _ _ _ q153 q155 q156) :);
                               have q169 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q83 q158 q168 :); (Cash.Proof.hfalse q169 :)
                             exact Classical.byContradiction q170)
  obtain ⟨x,hx,kx,w⟩ := Legal.max_interval (f := v) (by unfold v; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_sub J) (Plot.app (hf J) ‹Plot x›)) (Plot.app (Plot.app (legal_mul J) (legal_auto (2 * δ) J)) ‹Plot x›)) hab
  have ux : v a < v x := vb.trans_le (w b hab le_rfl)
  have px := lt_of_le_of_ne hx (fun eq => ux.ne (congrArg v eq))
  obtain ⟨y,hy,p,q⟩ := h x px kx δ pos
  have : v y ≤ v x := w y hy (p.le.trans kx)
  unfold v at this
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := lt_irrefl _ (by linear_combination q + (mul_pos (sub_pos.mpr pos) (sub_pos.mpr p)) + this : (0 : (R g)) < 0)
   exact Classical.byContradiction (fun (qq1 : ¬False) => qq2))

/-- A convenient squared-increment variant. -/
theorem mean_value_sq {a b : g.R} (hab : a ≤ b) (f : g.R → g.R) (hf : Legal f)
    (c : g.R) (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y ≤ f x + c * (y-x)^2) :
    f b ≤ f a := by
  refine mean_value hab f hf ?_
  intro y e k δ d
  let x := max a (y-δ/(|c|+1))
  have u : a ≤ x := le_max_left ..
  have v : x < y := max_lt e (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := |c| + 1
                                  have q3 := @instIsStrictOrderedRingR g
                                  let q4 : (Cash.Proof.Setup (R g)) := { f := instFieldR, o := instLinearOrderR, h := q3 }
                                  have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (R g) q4) (@Cash.Proof.azl (R g) q4 Cash.Proof.z)
                                  have q6 := @Cash.Proof.azr (R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps))
                                  have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (R g) q4 δ) q5 q6
                                  have q10 := fun (q8 : 0 < q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (R g) q4)
                                    (@Cash.Proof.azl (R g) q4 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q8
                                  have q12 := @Cash.Proof.cLeaf (R g) q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  let q13 := Cash.Proof.pre |c| 1 Cash.Proof.eps
                                  have q14 := @Cash.Proof.cLeaf (R g) q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q15 := Cash.Proof.both _ _ _ _ _ _ _ q12 q14 (@Cash.Proof.azl (R g) q4 Cash.Proof.z)
                                  have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normOne _ _) (@Cash.Proof.ajs _ _ _ _)) q15
                                  have q17 := @Cash.Proof.azl (R g) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13))
                                  have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (R g) q4) q16 q17
                                  have q20 := fun (q11 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 q11
                                  have q21 := And.right (And.right (@Cash.Rules.inv_rule (R g) q4 q2))
                                  have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (R g) q4) (@Cash.Proof.azl (R g) q4 Cash.Proof.z)
                                  have q24 := @Cash.Proof.azr (R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
                                  have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (R g) q4 (|c|)) q23 q24
                                  have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (And.left (@Cash.Rules.abs_rule (R g) q4 c))
                                  have q27 := @Cash.Proof.aj (R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
                                  have q28 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos (R g) q4 (⟨1, 0, 0⟩) rfl) q26 q27
                                  have q29 := @Cash.Proof.cLeaf (R g) q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q30 := @Cash.Proof.cLeaf (R g) q4 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl (R g) q4 Cash.Proof.z)
                                  have q33 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13))) =>
                                    have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q28 q31 :); (Cash.Proof.hfalse q32 :)
                                  have q34 := Or.resolve_right (Or.imp q10 q20 (And.left q21)) q33
                                  have q35 := @Cash.Proof.epsL (R g) q4 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                                  have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL δ _ _ _ 1 q35) (@Eq.refl Bool true)
                                  have q37 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 d) q34 q36
                                  have q38 := Eq.trans (@Cash.Rules.div_rule (R g) q4 δ q2) (@Cash.Proof.normMul _ _ δ _ _ _ _ (@Cash.Proof.normAtom (R g) q4 δ) (@Cash.Proof.normAtom _ _ _) q36)
                                  have q39 := @Cash.Proof.cLeaf (R g) q4 (Cash.Proof.pre δ 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (R g) q4 y) (Cash.Proof.normNeg _ _ _ q38 q39) (@Cash.Proof.ajs _ _ _ _)
                                  have q41 := @Cash.Proof.cLeaf (R g) q4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (R g) q4 y) q41
                                  have q43 := Cash.Proof.normSub _ _ _ _ _ q40 q42 (@Cash.Proof.left1 _ _ _ _ _ _ _ q41 (@Cash.Proof.azr _ _ _))
                                  have q46 := fun (q1 : ¬y - δ / q2 < y) => have q44 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 (Cash.Proof.negLT _ _ _ q1) :); have q45 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q37 q44 q39 :);
                                    (Cash.Proof.hfalse q45 :)
                                  exact Classical.byContradiction q46))
  have z : y-x ≤ δ/(|c|+1) := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingR g
                                  have q3 := @Cash.Rules.max_rule (R g) ({ f := instFieldR, o := instLinearOrderR, h := q2 }) a (y - δ / (|c| + 1))
                                  have q7 := fun (q1 : ¬y - x ≤ δ / (|c| + 1)) => have q4 : ((y - δ / (|c| + 1)) : (R g)) ≤ (max a (y - δ / (|c| + 1))) := ((And.left (And.right q3)) :);
                                    have q5 : ((δ / (|c| + 1)) : (R g)) < (y - max a (y - δ / (|c| + 1))) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q4 + q5 : (0 : (R g)) < 0) :)
                                  exact Classical.byContradiction q7)
  refine ⟨x,u,v,(h _ _ u v.le k).trans ?_⟩
  have r := (le_div_iff₀' (by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @instIsStrictOrderedRingR g
                               have q3 := @Cash.Rules.abs_rule (R g) ({ f := instFieldR, o := instLinearOrderR, h := q2 }) c
                               have q7 := fun (q1 : ¬0 < |c| + 1) => have q4 : (0 : (R g)) ≤ (|c|) := ((And.left q3) :); have q5 : ((|c| + 1) : (R g)) ≤ 0 := ((not_lt.mp q1) :);
                                 (lt_irrefl _ (by linear_combination q4 + q5 : (0 : (R g)) < 0) :)
                               exact Classical.byContradiction q7))).mp z
  have s : c*(y-x) ≤ δ := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingR g
                              have q3 := @Cash.Rules.abs_rule (R g) ({ f := instFieldR, o := instLinearOrderR, h := q2 }) c
                              have q7 := fun (q1 : ¬c * (y - x) ≤ δ) => have q4 : (c : (R g)) ≤ (|c|) := ((And.left (And.right q3)) :); have q5 : (δ : (R g)) < (c * (y - x)) := ((not_le.mp q1) :);
                                (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr v)) (sub_nonneg.mpr q4)) + q5 + r + v : (0 : (R g)) < 0) :)
                              exact Classical.byContradiction q7)
  (set_option backward.isDefEq.respectTransparency false in
   have q4 := fun (q1 : (¬f x + c * (y - x) ^ 2 ≤ f x + δ * (y - x) :)) => have q2 : ((f x + δ * (y - x)) : (R g)) < (f x + c * (y - x) ^ 2 :) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr v)) (sub_nonneg.mpr s)) + q2 : (0 : (R g)) < 0) :)
   exact Classical.byContradiction q4)

end NSA.Scale

namespace Arena.Pt

variable {g : Scale} {A : Arena g} {V : A.Obj} (X Y : V.Pt)

theorem tail_sq_lower (a b : g.R) :
    X.tail Y a ^ 2 + 2 * (b-a) * X.owe Y a ≤ X.tail Y b ^ 2 := by
  (suffices q0 : ∀ (x y : Scale.R g), max (x - y + a) 0 ^ 2 + 2 * (b - a) * max (x - y + a) 0 ≤ max (x - y + b) 0 ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q4 := Joint.stat_mul _ (2 * (b - a)) (Joint.stat_owe _ a q1 q2)
      have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
      exact Joint.stat_le _ (Joint.stat_add _ (Joint.stat_tail _ a q1 q2) q4) (Joint.stat_tail _ b q1 q2) (@Joint.last _ A V X Y (joint X Y) _ q7)); intro x y)
  let z := x-y+a
  let w := x-y+b
  change max z 0 ^ 2 + 2 * (b-a) * max z 0 ≤ max w 0 ^ 2
  have e : b-a = w-z := by (set_option backward.isDefEq.respectTransparency false in
                            have q3 := @Scale.instIsStrictOrderedRingR g
                            let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                            have q5 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 y) q5
                            have q7 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 x) q6 q7
                            have q9 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                            have q10 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf
                              ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)))
                            have q11 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normAtom (Scale.R g) q4 b) (Cash.Proof.left1 _ _ _ _ _ q9 q10)
                            have q12 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normAtom (Scale.R g) q4 a) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                            have q13 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q14 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q16 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q18 := Cash.Proof.normSub _ _ _ _ _ q11 (Cash.Proof.normNeg _ _ _ q12 q17) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 _ _ _ _ _ _ _ q13 (@Cash.Proof.azl _ _ _))
                              (@Cash.Proof.left1 _ _ _ _ _ _ _ q16 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _))
                            have q19 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q20 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q22 := Cash.Proof.normSub _ _ _ _ _ q18 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normSub _ _ b a _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 b) (@Cash.Proof.normNeg _ _ a _ _ (@Cash.Proof.normAtom
                              (Scale.R g) q4 a) q14) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z))) q21
                            have q23 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (b - a) (w - z)) => Cash.Proof.certify _ _ _ _ q22 q2
                            have q26 := fun (q24 : Cash.Proof.cmp Cash.Proof.Kind.gt (w - z) (b - a)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normSub _ _ b a _ _ _ (@Cash.Proof.normAtom
                              (Scale.R g) q4 b) (@Cash.Proof.normNeg _ _ a _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) q14) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normNeg _ _ _ _ _ q18 q21) q21) q24
                            have q28 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                            have q29 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q28
                            have q31 := fun (q27 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q30 := (Cash.Proof.hadd _ _ _ _ _ q27 q29 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :);
                              (Cash.Proof.hfalse q30 :)
                            have q34 := fun (q1 : ¬b - a = w - z) => have q32 := (Or.resolve_left (Or.imp q23 q26 (Cash.Proof.neCases _ _ _ q1)) q31 :); have q33 := (Cash.Proof.hadd _ _ _ _ _ q32 (@Cash.Proof.hz (Scale.R g) q4)
                              (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q33 :)
                            exact Classical.byContradiction q34)
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := max z 0
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := max w 0
   have q6 := @Scale.instIsStrictOrderedRingR g
   let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
   let q8 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   have q10 := And.right (@Cash.Rules.max_rule (Scale.R g) q7 z 0)
   have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom _ _ q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _))
     (And.left q10)
   have q12 := @Cash.Proof.cLeaf (Scale.R g) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q13 := Cash.Proof.pre w 1 Cash.Proof.eps
   have q14 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q13)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
   let q16 := Cash.Proof.pre z 1 Cash.Proof.eps
   have q17 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q16)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
   let q19 := Cash.Proof.pre q2 1 q13
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   let q21 := Cash.Proof.pre q2 1 q16
   let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q23 := Cash.Proof.mulR _ _ _ _ _ _ q15 q18 (@Cash.Proof.aj (Scale.R g) q7 q20 q22)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q19) (@Eq.refl Bool true)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q21) (@Eq.refl Bool true)
   let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   have q28 := @Cash.Proof.aj (Scale.R g) q7 q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
   have q30 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
   have q32 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom _ _ q2)) q31
   have q33 := @Cash.Proof.cLeaf (Scale.R g) q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 z) q33
   have q35 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 w) q34 q35
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q7 q13) rfl
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Scale.R g) q7 q16) rfl
   have q39 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 2, 0⟩ q16)
   have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q7 2) q36 (Cash.Proof.mulR _ _ _ _ _ _ q37 q38 q39)
   have q41 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q13)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q41 rfl
   have q43 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q16)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q43 rfl
   have q45 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 2, 0⟩ q21)
   have q46 := Cash.Proof.normMul _ _ _ _ _ q40 (@Cash.Proof.normAtom (Scale.R g) q7 q2) (Cash.Proof.mulL _ _ _ _ _ _ q42 q44 q45)
   have q47 := Cash.Proof.normAdd _ _ _ _ _ q32 q46 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   let q48 := Cash.Proof.pre q4 2 Cash.Proof.eps
   have q49 := @Cash.Proof.cLeaf (Scale.R g) q7 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
   have q52 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q4 _ (@Cash.Proof.normAtom _ _ q4)) q51
   have q53 := Cash.Proof.normSub _ _ _ _ _ q47 (Cash.Proof.normNeg _ _ _ q52 q49) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
   let q55 := Cash.Proof.pre q2 2 Cash.Proof.eps
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q7 q55) rfl
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q19) rfl
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q7 q48) rfl
   let q59 := Cash.Proof.leaf ⟨0, 1, 1⟩ q48
   have q60 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj (Scale.R g) q7 q20 q59)
   let q61 := Cash.Proof.leaf ⟨1, 0, 1⟩ q55
   let q62 := Cash.Proof.node q20 q59
   have q63 := Cash.Proof.mulL _ _ _ _ _ _ q56 q60 (@Cash.Proof.aj (Scale.R g) q7 q61 q62)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q21) rfl
   have q65 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q61 q62) q22
   have q67 := @Cash.Proof.cLeaf (Scale.R g) q7 q48 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q68 := @Cash.Proof.left1 (Scale.R g) _ q20 q59 (Cash.Proof.leaf ⟨1, 0, 1⟩ q48) Cash.Proof.z q20 q67 (@Cash.Proof.azr (Scale.R g) q7 q20)
   have q69 := Cash.Proof.left1 _ _ _ _ _ q68 (@Cash.Proof.aj (Scale.R g) q7 q61 q20)
   have q70 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q61 q20) q22
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q7 q48) rfl
   have q72 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hsq _ _ _ _ q51) (@Cash.Proof.hpos (Scale.R g) q7 (⟨1, 0, 1⟩) rfl) q71
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q7 q55) rfl
   have q76 := @Cash.Proof.cLeaf (Scale.R g) q7 q55 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q77 := @Cash.Proof.left0 (Scale.R g) _ q61 q20 (Cash.Proof.leaf ⟨0, 1, 1⟩ q55) Cash.Proof.z q20 q76 (@Cash.Proof.azl (Scale.R g) q7 q20)
   have q78 := Cash.Proof.left0 _ _ _ _ _ q77 (@Cash.Proof.aj (Scale.R g) q7 q20 q22)
   have q85 := fun (q83 : max z 0 = z) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ z q2 _ q9 _ (@Cash.Proof.normAtom (Scale.R g) q7 z) (@Cash.Proof.normNeg _ _ q2 _ q9 (@Cash.Proof.normAtom
     (Scale.R g) q7 q2) q12) (@Cash.Proof.ajs _ _ _ q9)) q83
   have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) (@Cash.Proof.normNeg _ _ q2 _ q9 (@Cash.Proof.normAtom (Scale.R g) q7 q2) q12) (@Cash.Proof.azl (Scale.R g) q7 q9)
   have q89 := fun (q86 : max z 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q87 q86
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q8) rfl
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q16) rfl
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj _ _ _ _)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 rfl
   let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q99 := Cash.Proof.mulL _ _ _ _ _ _ q31 q97 (@Cash.Proof.aj (Scale.R g) q7 q98 q22)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q55) rfl
   have q102 := Cash.Proof.mulL _ _ _ _ _ _ q101 q26 (@Cash.Proof.aj _ _ _ _)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q50 rfl
   have q104 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q8)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q104 rfl
   let q106 := Cash.Proof.pre q4 1 q8
   let q107 := Cash.Proof.leaf ⟨0, 1, 0⟩ q106
   let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
   have q109 := Cash.Proof.mulR _ _ _ _ _ _ q105 q103 (@Cash.Proof.ajs (Scale.R g) q7 q107 q108)
   have q110 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q8)
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q110 rfl
   have q112 := @Cash.Proof.mulR (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q98 q107 (Cash.Proof.node q98 q107) q31 q111 (@Cash.Proof.aj
     (Scale.R g) q7 q98 q107)
   have q113 := @Cash.Proof.aLeaf (Scale.R g) q7 q106 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q114 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q98 q108) (Cash.Proof.leaf ⟨0, 2, 0⟩ q106)
   have q115 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q98 q108) q113 q114
   have q116 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q112 q109 q115)
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q106) (@Eq.refl Bool true)
   have q118 := Cash.Proof.mulL _ _ _ _ _ _ q56 q71 (@Cash.Proof.aj _ _ q61 _)
   have q119 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q61 (Cash.Proof.leaf ⟨1, 0, 1⟩ q48)) q107
   have q120 := Cash.Proof.hmul _ _ _ _ _ q116 (@Cash.Proof.hpos (Scale.R g) q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q118 q117 q119)
   have q121 := @Cash.Proof.aLeaf (Scale.R g) q7 q55 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q122 := @Cash.Proof.cLeaf (Scale.R g) q7 q48 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q123 := Cash.Proof.right1 _ _ _ _ _ q122 (@Cash.Proof.azr (Scale.R g) q7 q20)
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q121 q123 (@Cash.Proof.aj (Scale.R g) q7 q98 q20)
   have q125 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q98 q20) (Cash.Proof.node q22 q107)
   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q124 (@Cash.Proof.ajs (Scale.R g) q7 q107 q22) q125
   have q128 := And.left (@Cash.Rules.max_rule (Scale.R g) q7 w 0)
   have q129 := @Cash.Proof.cLeaf (Scale.R g) q7 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q130 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 w) q129
   have q131 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q4) q130 (@Cash.Proof.ajs _ _ _ _)
   have q132 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q131 q128
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q14 rfl
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
   have q135 := @Cash.Proof.aj (Scale.R g) q7 q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ q106)
   have q136 := Cash.Proof.hmul _ _ _ _ _ q11 q132 (Cash.Proof.mulR _ _ _ _ _ _ q133 q134 q135)
   have q141 := fun (q1 : (¬q2 ^ 2 + 2 * (w - z) * q2 ≤ q4 ^ 2 :)) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 (@Cash.Proof.negLE _ _ _ _ q1) :); have q66 := (Cash.Proof.hmul _ _ _ _ _ q54 (@Cash.Proof.hpos
     (Scale.R g) q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q63 q64 q65) :); have q73 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q66 q72 (Cash.Proof.left0 _ _ _ _ _ q69 q70) :); have q81 := (fun
     (q5 : Cash.Proof.Holds Cash.Proof.Kind.ge q9) => have q24 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q11 q5 q12) q23 :); have q29 := (Cash.Proof.heqMul _ _ _ q24 (Cash.Proof.mulL _ _ _ _ _ _ q25 q26 q28) :);
     have q75 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ _ _ _ (Cash.Proof.heq _ _ q11 q5 q12) q31) q74 :); have q79 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q73 q75 q78 :);
     have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q79 (@Cash.Proof.both _ _ q27 _ q20 q22 _ _ _ (@Cash.Proof.cLeaf _ _ q19 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q21 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q80 :) :); have q127 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q120 q66 q126 :); have q137 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q127 q136
     (@Cash.Proof.both _ _ _ _ q27 _ q98 q22 _ (@Cash.Proof.left1 _ _ q98 q20 q27 _ q98 (@Cash.Proof.cLeaf _ _ q19 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ q98)) (@Cash.Proof.left1 _ _ q22 q107 _ _ q22 (@Cash.Proof.cLeaf _ _ q106 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ q22)) (@Cash.Proof.aj (Scale.R g) q7 q98 q22)) :); have q139 := (fun (q82 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)) => have q92 := (fun
     (q90 : Cash.Proof.Holds Cash.Proof.Kind.eq q9) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ q9 _ _ q90 q82 (@Cash.Proof.cLeaf _ _ q8 _ _ (@Eq.refl Bool true))) :); have q93 := (Or.resolve_right (Or.imp q85 q89
     (And.right q10)) q92 :); have q100 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q93 q96) q99 :); have q138 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q100 q102) q137
     (@Cash.Proof.both _ _ _ _ q98 q22 _ _ _ (@Cash.Proof.cLeaf _ _ q55 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q21 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q138 :) :);
     (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q81 q139 :)
   exact Classical.byContradiction q141)

theorem tail_sq_upper (a b : g.R) :
    X.tail Y b ^ 2 ≤ X.tail Y a ^ 2 + 2 * (b-a) * X.owe Y a + (b-a)^2 * V.mass := by
  (suffices q0 : ∀ (x y : Scale.R g), max (x - y + b) 0 ^ 2 ≤ max (x - y + a) 0 ^ 2 + 2 * (b - a) * max (x - y + a) 0 + (b - a) ^ 2 * 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q3 := @Joint.stat_mass g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q5 := Joint.stat_mul _ (2 * (b - a)) (Joint.stat_owe _ a q1 q2)
      have q6 := Joint.stat_add _ (Joint.stat_add _ (Joint.stat_tail _ a q1 q2) q5) (Joint.stat_mul _ ((b - a) ^ 2 :) q3)
      have q9 := fun (q7 : Scale.R g) (q8 : Scale.R g) => q0 q7 q8
      exact Joint.stat_le _ (Joint.stat_tail _ b q1 q2) q6 (@Joint.last _ A V X Y (joint X Y) _ q9)); intro x y)
  let z := x-y+a
  let w := x-y+b
  change max w 0 ^ 2 ≤ max z 0 ^ 2 + 2 * (b-a) * max z 0 + (b-a)^2 * 1
  have e : b-a = w-z := by (set_option backward.isDefEq.respectTransparency false in
                            have q3 := @Scale.instIsStrictOrderedRingR g
                            let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                            have q5 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 y) q5
                            have q7 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 x) q6 q7
                            have q9 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                            have q10 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf
                              ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)))
                            have q11 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normAtom (Scale.R g) q4 b) (Cash.Proof.left1 _ _ _ _ _ q9 q10)
                            have q12 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normAtom (Scale.R g) q4 a) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                            have q13 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q14 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q16 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q18 := Cash.Proof.normSub _ _ _ _ _ q11 (Cash.Proof.normNeg _ _ _ q12 q17) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 _ _ _ _ _ _ _ q13 (@Cash.Proof.azl _ _ _))
                              (@Cash.Proof.left1 _ _ _ _ _ _ _ q16 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _))
                            have q19 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q20 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q22 := Cash.Proof.normSub _ _ _ _ _ q18 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normSub _ _ b a _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 b) (@Cash.Proof.normNeg _ _ a _ _ (@Cash.Proof.normAtom
                              (Scale.R g) q4 a) q14) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z))) q21
                            have q23 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (b - a) (w - z)) => Cash.Proof.certify _ _ _ _ q22 q2
                            have q26 := fun (q24 : Cash.Proof.cmp Cash.Proof.Kind.gt (w - z) (b - a)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normSub _ _ b a _ _ _ (@Cash.Proof.normAtom
                              (Scale.R g) q4 b) (@Cash.Proof.normNeg _ _ a _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) q14) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normNeg _ _ _ _ _ q18 q21) q21) q24
                            have q28 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                            have q29 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q28
                            have q31 := fun (q27 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q30 := (Cash.Proof.hadd _ _ _ _ _ q27 q29 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :);
                              (Cash.Proof.hfalse q30 :)
                            have q34 := fun (q1 : ¬b - a = w - z) => have q32 := (Or.resolve_left (Or.imp q23 q26 (Cash.Proof.neCases _ _ _ q1)) q31 :); have q33 := (Cash.Proof.hadd _ _ _ _ _ q32 (@Cash.Proof.hz (Scale.R g) q4)
                              (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q33 :)
                            exact Classical.byContradiction q34)
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := max z 0
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   let q7 := Cash.Proof.pre (max w 0) 1 Cash.Proof.eps
   let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q9 := Cash.Proof.preB z _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
   let q11 := Cash.Proof.pre z 1 Cash.Proof.eps
   have q12 := Cash.Proof.preR w _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q11)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q12 rfl
   have q14 := Cash.Proof.mulR _ _ _ _ _ _ q10 q13 (@Cash.Proof.aj _ _ _ _)
   have q15 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q11)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q15 rfl
   have q17 := Cash.Proof.preB w _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q19 := Cash.Proof.mulR _ _ _ _ _ _ q16 q18 (@Cash.Proof.ajs _ _ _ _)
   let q20 := Cash.Proof.pre z 2 Cash.Proof.eps
   let q21 := Cash.Proof.pre w 2 Cash.Proof.eps
   let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   have q23 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) q22
   let q24 := Cash.Proof.pre w 1 q11
   have q25 := @Cash.Proof.aLeaf (Scale.R g) q6 q24 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q26 := Cash.Proof.both _ _ _ _ _ _ _ q23 q25 (@Cash.Proof.aj _ _ _ _)
   have q27 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q11)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q27 rfl
   let q29 := Cash.Proof.pre w 1 Cash.Proof.eps
   have q30 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q29)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q30 rfl
   let q32 := Cash.Proof.pre q2 1 q11
   let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
   let q34 := Cash.Proof.pre q2 1 q29
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   have q36 := Cash.Proof.mulL _ _ _ _ _ _ q28 q31 (@Cash.Proof.ajs (Scale.R g) q6 q33 q35)
   have q37 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q14 q19 q26) q36 (@Cash.Proof.aj _ _ _ _)
   have q38 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q11)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 rfl
   have q40 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q29)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q40 rfl
   have q42 := @Cash.Proof.mulR (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) q33 q35 (Cash.Proof.node q35 q33) q39 q41 (@Cash.Proof.ajs
     (Scale.R g) q6 q33 q35)
   have q43 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   have q45 := Cash.Proof.mulR _ _ _ _ _ _ q42 q44 (@Cash.Proof.ajs _ _ _ _)
   let q46 := Cash.Proof.leaf ⟨0, 2, 0⟩ q24
   let q47 := Cash.Proof.pre q2 2 Cash.Proof.eps
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   let q49 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) q22
   let q50 := Cash.Proof.node q46 q48
   have q51 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q46 q48) (@Cash.Proof.aj (Scale.R g) q6 q49 q50)
   have q52 := @Cash.Proof.aLeaf (Scale.R g) q6 q34 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q53 := @Cash.Proof.aLeaf (Scale.R g) q6 q32 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q54 := Cash.Proof.leaf ⟨2, 0, 0⟩ q34
   let q55 := Cash.Proof.leaf ⟨0, 2, 0⟩ q32
   have q56 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.aj (Scale.R g) q6 q54 q55)
   let q57 := Cash.Proof.node q54 q55
   have q58 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q49 q50) q57
   have q59 := Cash.Proof.mulL _ _ _ _ _ _ q37 q45 (Cash.Proof.both _ _ _ _ _ _ _ q51 q56 q58)
   have q60 := @Cash.Proof.cLeaf (Scale.R g) q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 z) q60
   have q62 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 w) q61 q62
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q11) rfl
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q29) rfl
   have q66 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ q11) (Cash.Proof.leaf ⟨2, 0, 0⟩ q29)
   have q67 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q6 2) q63 (Cash.Proof.mulR _ _ _ _ _ _ q64 q65 q66)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q27 rfl
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q30 rfl
   have q70 := @Cash.Proof.mulL (Scale.R g) _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q11) (Cash.Proof.leaf ⟨2, 0, 0⟩ q29) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) q55 q54 q57 q68 q69 (@Cash.Proof.ajs (Scale.R g) q6 q55 q54)
   have q71 := Cash.Proof.normMul _ _ _ _ _ q67 (@Cash.Proof.normAtom (Scale.R g) q6 q2) q70
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   have q73 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom (Scale.R g) q6 q2)) q72
   have q74 := Cash.Proof.normAdd _ _ _ _ _ q73 q71 (@Cash.Proof.aj (Scale.R g) q6 q48 q57)
   have q75 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ q63) (@Cash.Proof.mulL _ _ _ _ _ _ _ _ (@Cash.Proof.mulR _ _ _ _ _ _ _ _ (@Cash.Proof.mLeaf _ _ q11 q11 q20 _ _ _ q9 rfl)
     (@Cash.Proof.mLeaf _ _ q11 q29 q24 _ _ _ q12 rfl) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.mulR _ _ _ _ _ _ q22 _ (@Cash.Proof.mLeaf _ _ q29 q11 q24 _ _ _ q15 rfl) (@Cash.Proof.mLeaf _ _ q29 q29 q21 _ _ _ q17 rfl)
     (@Cash.Proof.ajs _ _ _ q22)) q26)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q20) rfl
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q21) rfl
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q24) rfl
   have q79 := @Cash.Proof.mulL (Scale.R g) _ q49 q46 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q49 q46 (Cash.Proof.node q49 q46) (Cash.Proof.mulL _ _ _ _ _ _ q76 q77 q23) q78 (@Cash.Proof.aj (Scale.R g) q6 q49 q46)
   have q80 := Cash.Proof.normMul _ _ _ _ _ q75 (@Cash.Proof.normOne (Scale.R g) q6) q79
   have q81 := Cash.Proof.normAdd _ _ _ _ _ q74 q80 (@Cash.Proof.left0 _ _ q48 q57 _ _ _ (@Cash.Proof.right1 _ _ q49 q46 q48 q50 _ (@Cash.Proof.ajs _ _ q48 q46) (@Cash.Proof.aj (Scale.R g) q6 q49 q50)) q58)
   have q82 := @Cash.Proof.cLeaf (Scale.R g) q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q83 := @Cash.Proof.cLeaf (Scale.R g) q6 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := Cash.Proof.both _ _ _ _ _ _ _ q82 q83 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q85 := @Cash.Proof.cLeaf (Scale.R g) q6 q24 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q86 := @Cash.Proof.cLeaf (Scale.R g) q6 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := Cash.Proof.both _ _ _ _ _ _ _ q85 q86 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q88 := Cash.Proof.both _ _ _ _ _ _ _ q84 q87 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q89 := @Cash.Proof.cLeaf (Scale.R g) q6 q34 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q90 := @Cash.Proof.cLeaf (Scale.R g) q6 q32 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q91 := @Cash.Proof.both (Scale.R g) _ q54 q55 (Cash.Proof.leaf ⟨0, 2, 0⟩ q34) (Cash.Proof.leaf ⟨2, 0, 0⟩ q32) Cash.Proof.z Cash.Proof.z Cash.Proof.z q89 q90 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q88 q91 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q93 := Cash.Proof.pre (max w 0) 2 Cash.Proof.eps
   let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q93
   let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   let q96 := Cash.Proof.leaf ⟨2, 0, 0⟩ q24
   let q97 := Cash.Proof.node q95 q94
   have q98 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q94 q95) (@Cash.Proof.aj (Scale.R g) q6 q96 q97)
   let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   let q100 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) q99
   let q101 := Cash.Proof.node q96 q97
   have q102 := Cash.Proof.right1 _ _ _ _ _ q98 (@Cash.Proof.aj (Scale.R g) q6 q100 q101)
   let q103 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q34) (Cash.Proof.leaf ⟨2, 0, 0⟩ q32)
   have q104 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q100 q101) q103
   have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.powDouble _ _ _ 1 _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.mLeaf _ _ q7 q7 _ _ _ _ (@Cash.Proof.preB _ _ _ _ _ _ 1 1 (@Cash.Proof.epsL
     (Scale.R g) q6 Cash.Proof.eps)) rfl)) (Cash.Proof.normNeg _ _ _ q81 q92) (Cash.Proof.right0 _ _ _ _ _ q102 q104)
   have q107 := And.right (@Cash.Rules.max_rule (Scale.R g) q6 w 0)
   have q108 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z))
     (@Cash.Proof.azr _ _ _)) (And.left q107)
   have q109 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := Cash.Proof.preB (max w 0) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q93) rfl
   have q114 := @Cash.Proof.cLeaf (Scale.R g) q6 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := @Cash.Proof.left1 (Scale.R g) _ q95 q94 (Cash.Proof.leaf ⟨0, 1, 0⟩ q93) Cash.Proof.z q95 q114 (@Cash.Proof.azr (Scale.R g) q6 q95)
   have q116 := Cash.Proof.left1 _ _ _ _ _ q115 (@Cash.Proof.aj (Scale.R g) q6 q96 q95)
   let q117 := Cash.Proof.node q96 q95
   have q118 := Cash.Proof.left1 _ _ _ _ _ q116 (@Cash.Proof.aj (Scale.R g) q6 q100 q117)
   have q119 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q100 q117) q103
   have q126 := fun (q124 : max w 0 = w) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ w _ _ q8 _ (@Cash.Proof.normAtom (Scale.R g) q6 w) (@Cash.Proof.normNeg _ _ _ _ q8 (@Cash.Proof.normAtom _ _ _) q109)
     (@Cash.Proof.aj _ _ _ q8)) q124
   have q128 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q6) (@Cash.Proof.normNeg _ _ _ _ q8 (@Cash.Proof.normAtom _ _ _) q109) (@Cash.Proof.azl (Scale.R g) q6 q8)
   have q130 := fun (q127 : max w 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q128 q127
   have q135 := Cash.Proof.preR z _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q7)
   have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q135 rfl
   have q137 := Cash.Proof.preR w _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q7)
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q137 rfl
   let q139 := Cash.Proof.pre z 1 q7
   let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q139
   let q141 := Cash.Proof.pre w 1 q7
   let q142 := Cash.Proof.leaf ⟨1, 0, 0⟩ q141
   have q143 := Cash.Proof.mulR _ _ _ _ _ _ q136 q138 (@Cash.Proof.ajs (Scale.R g) q6 q140 q142)
   have q144 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q7)
   have q145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q144 rfl
   let q146 := Cash.Proof.pre q2 1 q7
   let q147 := Cash.Proof.leaf ⟨1, 0, 0⟩ q146
   have q148 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.node q142 q140) q147
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q30 rfl
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
   have q152 := Cash.Proof.mulR _ _ _ _ _ _ q150 q151 (@Cash.Proof.ajs _ _ _ q99)
   let q153 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   let q154 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
   have q155 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q99 q153) q154
   let q156 := Cash.Proof.node q153 q147
   have q157 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q153 q147) (@Cash.Proof.aj (Scale.R g) q6 q99 q156)
   let q158 := Cash.Proof.node q142 q154
   have q159 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q154 q142) (@Cash.Proof.aj (Scale.R g) q6 q158 q140)
   have q160 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q99 q156) (Cash.Proof.node q158 q140)
   have q161 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q152 q149 q155) (Cash.Proof.mulR _ _ _ _ _ _ q143 q145 q148) (Cash.Proof.both _ _ _ _ _ _ _ q157 q159 q160)
   have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q21) rfl
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q24) rfl
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q146) (@Eq.refl Bool true)
   let q165 := Cash.Proof.leaf ⟨0, 1, 0⟩ q146
   have q166 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q165
   have q167 := @Cash.Proof.aj (Scale.R g) q6 q22 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q165)
   have q168 := Cash.Proof.mulL _ _ _ _ _ _ q162 (Cash.Proof.mulL _ _ _ _ _ _ q163 q164 q166) q167
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q139) (@Eq.refl Bool true)
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q141) (@Eq.refl Bool true)
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q34) (@Eq.refl Bool true)
   let q172 := Cash.Proof.leaf ⟨0, 1, 0⟩ q141
   have q173 := Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@Cash.Proof.aj (Scale.R g) q6 q172 q35)
   have q174 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q172 q35) (Cash.Proof.leaf ⟨1, 0, 0⟩ q139)
   have q175 := Cash.Proof.mulL _ _ _ _ _ _ q168 (Cash.Proof.mulL _ _ _ _ _ _ q173 q169 q174) (@Cash.Proof.aj _ _ _ _)
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q24) rfl
   have q178 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q47) rfl
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q93) rfl
   have q180 := Cash.Proof.mulL _ _ _ _ _ _ q178 q179 (@Cash.Proof.aj _ _ _ _)
   let q181 := Cash.Proof.leaf ⟨1, 0, 1⟩ q93
   let q182 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q47) q181
   have q183 := Cash.Proof.mulL _ _ _ _ _ _ q177 q180 (@Cash.Proof.aj (Scale.R g) q6 q153 q182)
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q20) rfl
   have q185 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q21) rfl
   let q186 := Cash.Proof.leaf ⟨0, 1, 1⟩ q21
   have q187 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 1⟩ q20) q186
   let q188 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q20) q186
   let q189 := Cash.Proof.node q153 q182
   have q190 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q184 q185 q187) q183 (@Cash.Proof.aj (Scale.R g) q6 q188 q189)
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q34) rfl
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q32) (@Eq.refl Bool true)
   let q193 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q194 := Cash.Proof.mulL _ _ _ _ _ _ q191 q192 (@Cash.Proof.aj (Scale.R g) q6 q154 q193)
   have q195 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q188 q189) (Cash.Proof.node q154 q193)
   have q197 := Cash.Proof.hsq _ _ (@Cash.Proof.mulL _ _ _ _ _ _ _ _ (@Cash.Proof.mulR _ _ _ _ _ _ q33 _ q10 q28 (@Cash.Proof.aj _ _ _ q33)) (@Cash.Proof.mulR _ _ _ _ _ q33 q48 _ q39 q44 (@Cash.Proof.ajs _ _ q33 q48))
     (@Cash.Proof.both _ _ _ q33 q48 q33 _ q55 _ (@Cash.Proof.aj _ _ _ q48) q53 (@Cash.Proof.aj _ _ _ q55)))
   have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q32) rfl
   have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q20) rfl
   have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q47) rfl
   have q201 := Cash.Proof.mulL _ _ _ _ _ _ q199 q200 (@Cash.Proof.aj _ _ _ _)
   have q202 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q20) (Cash.Proof.leaf ⟨1, 0, 1⟩ q47)) q33
   have q203 := Cash.Proof.hmul _ _ _ _ _ q197 (@Cash.Proof.hpos (Scale.R g) q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q201 q198 q202)
   have q204 := @Cash.Proof.cLeaf (Scale.R g) q6 q20 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q205 := Cash.Proof.left0 _ _ _ _ _ q204 (@Cash.Proof.azl (Scale.R g) q6 q186)
   have q206 := @Cash.Proof.cLeaf (Scale.R g) q6 q47 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q207 := @Cash.Proof.left0 (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 1⟩ q47) q181 (Cash.Proof.leaf ⟨1, 0, 1⟩ q47) Cash.Proof.z q181 q206 (@Cash.Proof.azl (Scale.R g) q6 q181)
   have q208 := Cash.Proof.left1 _ _ _ _ _ q207 (@Cash.Proof.aj (Scale.R g) q6 q153 q181)
   let q209 := Cash.Proof.node q153 q181
   have q210 := Cash.Proof.both _ _ _ _ _ _ _ q205 q208 (@Cash.Proof.aj (Scale.R g) q6 q186 q209)
   have q211 := @Cash.Proof.cLeaf (Scale.R g) q6 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q212 := @Cash.Proof.left1 (Scale.R g) _ q154 q193 q33 Cash.Proof.z q154 q211 (@Cash.Proof.azr (Scale.R g) q6 q154)
   have q213 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q186 q209) q154
   have q215 := And.left (@Cash.Rules.max_rule (Scale.R g) q6 z 0)
   have q216 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 z _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q2) q61 (@Cash.Proof.ajs _ _ _ _)) q215
   have q217 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q135 rfl
   have q218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 rfl
   have q219 := @Cash.Proof.mulR (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q140 q147 (Cash.Proof.node q147 q140) q217 q218 (@Cash.Proof.ajs
     (Scale.R g) q6 q140 q147)
   have q220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q221 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q7)
   have q222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q221 rfl
   have q223 := @Cash.Proof.mulR (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) q22 q172 (Cash.Proof.node q22 q172) q220 q222 (@Cash.Proof.aj (Scale.R g) q6 q22 q172)
   have q224 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q137 rfl
   have q225 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q110 rfl
   have q226 := @Cash.Proof.mulR (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) q8 q8 q172 q94 (Cash.Proof.node q94 q172) q224 q225 (@Cash.Proof.ajs (Scale.R g) q6 q172 q94)
   have q227 := @Cash.Proof.aLeaf (Scale.R g) q6 q141 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q228 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q22 q94) (Cash.Proof.leaf ⟨0, 2, 0⟩ q141)
   have q229 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q22 q94) q227 q228
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q141) rfl
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q21) rfl
   have q233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q93) rfl
   have q234 := Cash.Proof.mulL _ _ _ _ _ _ q232 q233 (@Cash.Proof.aj _ _ q186 _)
   have q235 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q186 (Cash.Proof.leaf ⟨0, 1, 1⟩ q93)) q142
   have q238 := @Cash.Proof.aLeaf (Scale.R g) q6 q21 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q239 := @Cash.Proof.cLeaf (Scale.R g) q6 q93 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q240 := @Cash.Proof.right0 (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 1⟩ q93) q147 q181 Cash.Proof.z q147 q239 (@Cash.Proof.azl (Scale.R g) q6 q147)
   have q241 := Cash.Proof.left1 _ _ _ _ _ q240 (@Cash.Proof.aj (Scale.R g) q6 q153 q147)
   have q242 := Cash.Proof.both _ _ _ _ _ _ _ q238 q241 (@Cash.Proof.aj (Scale.R g) q6 q99 q156)
   have q244 := @Cash.Proof.cLeaf (Scale.R g) q6 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q245 := @Cash.Proof.cLeaf (Scale.R g) q6 q146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q246 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q165 q153 q147 Cash.Proof.z Cash.Proof.z Cash.Proof.z q244 q245 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q247 := Cash.Proof.both _ _ _ _ _ _ _ q83 q246 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q248 := @Cash.Proof.cLeaf (Scale.R g) q6 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q249 := @Cash.Proof.cLeaf (Scale.R g) q6 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q250 := @Cash.Proof.both (Scale.R g) _ q172 q35 q142 q154 Cash.Proof.z Cash.Proof.z Cash.Proof.z q248 q249 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q251 := @Cash.Proof.cLeaf (Scale.R g) q6 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q252 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.node q172 q35) (Cash.Proof.leaf ⟨1, 0, 0⟩ q139) q158 q140 Cash.Proof.z Cash.Proof.z Cash.Proof.z q250 q251 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q253 := Cash.Proof.both _ _ _ _ _ _ _ q247 q252 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q257 := fun (q1 : (¬max w 0 ^ 2 ≤ q2 ^ 2 + 2 * (w - z) * q2 + (w - z) ^ 2 * 1 :)) => have q106 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q105 (@Cash.Proof.negLE _ _ _ _ q1) :); have q122 := (fun
     (q4 : Cash.Proof.Holds Cash.Proof.Kind.ge q8) => have q112 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q108 q4 q109) q111 :); have q120 := (Cash.Proof.hadd _ _ _ _ _ q106 (Cash.Proof.heqMul _ _ _ q112 q113)
     (Cash.Proof.left0 _ _ _ _ _ q118 q119) :); have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hsq _ _ q59) q120 q92 :); (Cash.Proof.hfalse q121 :) :); have q196 := (Cash.Proof.hmul _ _ _ _ _ q106 (@Cash.Proof.hpos
     (Scale.R g) q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q190 q194 q195) :); have q214 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q196 q203 (Cash.Proof.both _ _ _ _ _ _ _ q210 q212 q213) :); have q255 := (fun
     (q123 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)) => have q133 := (fun (q131 : Cash.Proof.Holds Cash.Proof.Kind.eq q8) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ q8 _ _ q131 q123
     (@Cash.Proof.cLeaf _ _ q7 _ _ rfl)) :); have q134 := (Or.resolve_right (Or.imp q126 q130 (And.right q107)) q133 :); have q176 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q134 q161) q175 :);
     have q230 := (Cash.Proof.heqMul _ _ _ q134 (Cash.Proof.mulL _ _ _ _ _ _ q223 q226 q229) :); have q236 := (Cash.Proof.heqMul _ _ _ q230 (Cash.Proof.mulL _ _ _ _ _ _ q234 q231 q235) :);
     have q237 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q108 q216 q219) q236 (@Cash.Proof.both _ _ q147 q140 _ q142 _ _ _ (@Cash.Proof.right1 _ _ q186 _ q147 _ _ (@Cash.Proof.ajs _ _ q147 _)
     (@Cash.Proof.aj _ _ q186 _)) (@Cash.Proof.ajs (Scale.R g) q6 q140 q142) (@Cash.Proof.aj _ _ _ _)) :); have q243 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q214 q237
     (Cash.Proof.both _ _ _ _ _ _ _ q242 q159 q160) :); have q254 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q176 q243 q253 :); (Cash.Proof.hfalse q254 :) :);
     (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q122 q255 :)
   exact Classical.byContradiction q257)

variable {B : Arena g} {U : B.Obj} (Z W : U.Pt)

/-- If the owe of one pair dominates on a window, so does the
change in squared tail across the window. -/
theorem tail_change_le {a b : g.R} (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t ≤ b → X.owe Y t ≤ Z.owe W t) :
    X.tail Y b ^ 2 - X.tail Y a ^ 2 ≤ Z.tail W b ^ 2 - Z.tail W a ^ 2 := by
  have := Scale.mean_value_sq hab (fun t => X.tail Y t ^ 2 - Z.tail W t ^ 2)
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tail J) (legal_auto V J)) (legal_auto X J)) (legal_auto Y J)) ‹Plot x›)))
          (Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tail J) (legal_auto U J)) (legal_auto Z J)) (legal_auto W J)) ‹Plot x›))) V.mass (by
      intro x y p q r
      (set_option backward.isDefEq.respectTransparency false in
       have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have qq8 := fun (qq1 : (¬tail X Y y ^ 2 - tail Z W y ^ 2 ≤ tail X Y x ^ 2 - tail Z W x ^ 2 + Obj.mass V * (y - x) ^ 2 :)) => have qq2 : ((owe X Y x) : (Scale.R g)) ≤ (owe Z W x) := ((h _ p (LE.le.trans q r)) :);
         have qq4 : ((tail Z W x ^ 2 + 2 * (y - x) * owe Z W x :) : (Scale.R g)) ≤ (tail Z W y ^ 2 :) := ((@tail_sq_lower g B U Z W x y) :);
         have qq5 : ((tail X Y x ^ 2 - tail Z W x ^ 2 + Obj.mass V * (y - x) ^ 2 :) : (Scale.R g)) < (tail X Y y ^ 2 - tail Z W y ^ 2 :) := ((not_le.mp qq1) :);
         have qq6 : ((tail X Y y ^ 2 :) : (Scale.R g)) ≤ (tail X Y x ^ 2 + 2 * (y - x) * owe X Y x + (y - x) ^ 2 * Obj.mass V :) := ((@tail_sq_upper g A V X Y x y) :);
         (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr qq2)) + (1 / 2) * qq4 + (1 / 2) * qq5 + (1 / 2) * qq6 : (0 : (Scale.R g)) < 0) :)
       exact Classical.byContradiction qq8))
  (set_option backward.isDefEq.respectTransparency false in
   have q4 := fun (q1 : (¬tail X Y b ^ 2 - tail X Y a ^ 2 ≤ tail Z W b ^ 2 - tail Z W a ^ 2 :)) => have q2 : ((tail Z W b ^ 2 - tail Z W a ^ 2 :) : (Scale.R g)) < (tail X Y b ^ 2 - tail X Y a ^ 2 :) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination this + q2 : (0 : (Scale.R g)) < 0) :)
   exact Classical.byContradiction q4)

theorem tail_le_of_owe_le (b : g.R) (h : ∀ t, t ≤ b → X.owe Y t ≤ Z.owe W t) :
    X.tail Y b ≤ Z.tail W b := by
  obtain ⟨r,_,hr⟩ := X.exists_box
  obtain ⟨s,_,hs⟩ := Y.exists_box
  let a := min b (-r-s)
  have u := tail_change_le X Y Z W (show a ≤ b from min_le_left ..)
    (fun _ _ e => h _ e)
  have e : X.tail Y a = 0 := hr.tail_zero hs (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Scale.instIsStrictOrderedRingR g
                                                  have q3 := @Cash.Rules.min_rule (Scale.R g) ({ f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }) b (-r - s)
                                                  have q7 := fun (q1 : ¬r + s + a ≤ 0) => have q4 : ((min b (-r - s)) : (Scale.R g)) ≤ (-r - s) := ((And.left (And.right q3)) :);
                                                    have q5 : (0 : (Scale.R g)) < (r + s + min b (-r - s)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q4 + q5 : (0 : (Scale.R g)) < 0) :)
                                                  exact Classical.byContradiction q7))
  rw [e] at u
  (set_option backward.isDefEq.respectTransparency false in
   have q8 := fun (q1 : ¬tail X Y b ≤ tail Z W b) => have q2 : ((tail Z W b) : (Scale.R g)) < (tail X Y b) := ((not_le.mp q1) :); have q3 : (0 : (Scale.R g)) ≤ (tail Z W b) := ((@tail_nonneg g B U Z W b) :);
     have q4 : ((tail Z W b) : (Scale.R g)) < (tail X Y b) := ((not_le.mp q1) :); have q5 : ((tail Z W b) : (Scale.R g)) < (tail X Y b) := ((not_le.mp q1) :); have q6 : (0 : (Scale.R g)) ≤ (tail Z W b) := ((@tail_nonneg g B U Z W b) :);
     (lt_irrefl _ (by linear_combination u + (mul_nonneg (le_of_lt (sub_pos.mpr q2)) (sub_nonneg.mpr q3)) + (mul_self_nonneg (tail Z W a)) + (mul_pos (sub_pos.mpr q4) (add_pos_of_pos_of_nonneg (sub_pos.mpr q5)
                        (sub_nonneg.mpr q6))) : (0 : (Scale.R g)) < 0) :)
   exact Classical.byContradiction q8)

theorem d_le_of_owe_le
    (h : ∀ t, t ≤ 0 → X.owe Y t ≤ Z.owe W t)
    (k : ∀ t, t ≤ 0 → Y.owe X t ≤ W.owe Z t) :
    X.d Y ≤ Z.d W := by
  have u := X.tail_sum Y 0
  have v := Z.tail_sum W 0
  simp only [neg_zero,shift_zero] at u v
  (set_option backward.isDefEq.respectTransparency false in
   have q14 := fun (q1 : ¬d X Y ≤ d Z W) => have q2 : ((d Z W) : (Scale.R g)) < (d X Y) := ((not_le.mp q1) :); have q3 : (0 : (Scale.R g)) ≤ (d Z W) := ((@d_nonneg g B U Z W) :);
     have q4 : ((d Z W) : (Scale.R g)) < (d X Y) := ((not_le.mp q1) :); have q5 : (0 : (Scale.R g)) ≤ (tail W Z 0) := ((@tail_nonneg g B U W Z 0) :);
     have q6 : ((tail Y X 0) : (Scale.R g)) ≤ (tail W Z 0) := ((tail_le_of_owe_le _ _ _ _ _ k) :); have q7 : (0 : (Scale.R g)) ≤ (tail Y X 0) := ((@tail_nonneg g A V Y X 0) :);
     have q8 : ((tail Y X 0) : (Scale.R g)) ≤ (tail W Z 0) := ((tail_le_of_owe_le _ _ _ _ _ k) :); have q9 : (0 : (Scale.R g)) ≤ (d Z W) := ((@d_nonneg g B U Z W) :); have q10 : ((d Z W) : (Scale.R g)) < (d X Y) := ((not_le.mp q1) :);
     have q11 : (0 : (Scale.R g)) ≤ (tail X Y 0) := ((@tail_nonneg g A V X Y 0) :); have q12 : ((tail X Y 0) : (Scale.R g)) ≤ (tail Z W 0) := ((tail_le_of_owe_le _ _ _ _ _ h) :);
     (lt_irrefl _ (by linear_combination (mul_self_nonneg (tail X Y 0 + -1 * tail Z W 0)) + (-(1)) * u + (mul_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr q2) (sub_nonneg.mpr q3)) (sub_pos.mpr q4)) + (mul_nonneg (sub_nonneg.mpr q5)
                        (sub_nonneg.mpr q6)) + v + (mul_nonneg (sub_nonneg.mpr q7) (sub_nonneg.mpr q8)) + (mul_nonneg (sub_nonneg.mpr q9) (le_of_lt (sub_pos.mpr q10))) + 2 * (mul_nonneg (sub_nonneg.mpr q11)
                        (sub_nonneg.mpr q12)) : (0 : (Scale.R g)) < 0) :)
   exact Classical.byContradiction q14)

end Arena.Pt
end
end
end OAI.NumberTheory.RankCircuits
