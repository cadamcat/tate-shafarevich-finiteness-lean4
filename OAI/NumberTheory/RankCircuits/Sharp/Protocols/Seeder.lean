-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Flight
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Ticketed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

/-- A pair of operating bands for exchange. -/
structure Gap (t s : Wing) (ε : ℝ) : Prop where
  a : t.a = s.a
  m : t.m = s.m
  L : t.L = s.L
  pos : 0 < ε
  small : ε ≤ 1
  left : s.b.a + ε*t.a ≤ t.b.a
  right : t.b.b + ε*t.a ≤ s.b.b
  price : s.p - t.p ≤ 8*ε

/-- Seed protocol width tax. -/
def delay (t : Wing) (D ε : ℝ) := D * log (2*t.L/ε)

variable {t s : Wing} {D ε v : ℝ} {ι : K →+* F} [Fintype N]

namespace Gap
variable (g : Gap t s ε)
include g

theorem rate : s.q + ε - t.q ≤ 9*ε := by
  rw [Wing.q_eq,Wing.q_eq,g.m,g.L]
  have r : s.m/(s.L:ℝ) ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : ℝ := Nat.cast s.m
                                  let q3 : ℝ := Nat.cast s.L
                                  let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  let q6 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps
                                  have q8 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                  have q9 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q9
                                  have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q10 (@Cash.Proof.ajs ℝ _ _ _)
                                  have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (And.left (mL s))
                                  have q13 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q14 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                  have q16 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q17 := Cash.Proof.both _ _ _ _ _ _ _ q9 q16 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                  have q18 := Cash.L.negD _ _ 6 q17 (Cash.L.negD _ _ 5 q15 (Cash.L.packD _ _ q12))
                                  have q20 := fun (q7 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _)
                                    (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q7 q8 q18 (@Cash.L.topD ℝ _ _) rfl
                                  have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 q2 _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ q2 _ _ (@Cash.Proof.normAtom ℝ q5 q2) q14)
                                    (@Cash.Proof.aj ℝ _ _ _)) (And.left (And.right (mL s)))
                                  have q22 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q23 := Cash.Proof.both _ _ _ _ _ _ _ q22 q16 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                  have q25 := fun (q4 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                    (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkGiven ℝ _ _ q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                    (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 6 _ (Cash.L.refute _ _ q20) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q23
                                    (Cash.L.packD _ _ q21)) q4 rfl
                                  have q26 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q27 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                  let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                  let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)
                                  have q31 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q29 q30) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q28 (Cash.L.refute _ _ q25))
                                  let q33 := q3⁻¹
                                  let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q33 1 Cash.Proof.eps))
                                  let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q34) 1 Cash.Proof.eps)
                                  have q36 := Cash.Proof.left0 _ _ _ _ _ q13 (@Cash.Proof.azl ℝ q5 q34)
                                  have q37 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q33 1 Cash.Proof.eps)
                                  have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q37) rfl
                                  have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q33) q38
                                  have q40 := @Cash.Proof.ajs ℝ q5 q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                  have q41 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 q3) q39) q10 q40
                                  have q43 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q2 1 (Cash.Proof.pre q33 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q44 := Cash.Proof.both _ _ _ _ _ _ _ q13 q43 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                  let q50 := Cash.Proof.node q35 (Cash.Proof.node q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)))
                                  have q51 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                  have q52 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ q5 q33)) (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹))
                                  have q53 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps))
                                  have q54 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q55 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q56 := Cash.Proof.both _ _ _ _ _ _ _ q54 q55 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                  have q57 := Cash.Proof.left1 _ _ _ _ _ q56 (@Cash.Proof.azr ℝ q5 q35)
                                  have q58 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q51 q52 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q34) q38 q53 q57
                                  have q61 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
                                  have q70 := fun (q68 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q51 (@Cash.L.linkGiven ℝ _ _ q3 _ q30
                                    (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ q30 _ _ q27
                                    (@Cash.Proof.azr ℝ _ _)) _ _ 6 _ (Cash.L.refute _ _ q20) q68 (Cash.L.negD _ _ 5 q23 (Cash.L.packD _ _ q21)) (@Cash.L.topD ℝ _ _) rfl
                                  have q72 := fun (q66 : q3 ≤ 0) => have q67 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.normNeg ℝ _ q3 _ _
                                    (@Cash.Proof.normAtom ℝ _ q3) q22) (@Cash.Proof.azl ℝ _ _)) q66 :); have q71 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q67) (Cash.L.negD _ _ _ q22 (Cash.L.refute _ _ q70)) :); (Cash.L.botD _ q71 :)
                                  have q73 := fun (q60 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q33 1 Cash.Proof.eps)) 6) => have q65 := (fun (q62 : 0 < q33) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                    (@Cash.Proof.normSub ℝ _ q33 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q33) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q62 :);
                                    have q64 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q63) q60 :); (Cash.L.botD _ q64 :) :); (Or.elim (And.left q61) q65 q72 :)
                                  have q75 := fun (q59 : Cash.L.D q34 6) => Cash.L.Product.conflict _ _ _ q38 _ _ _ (Cash.L.refute _ _ q20) (Cash.L.refute _ _ q73) q59 rfl
                                  have q76 := @Cash.L.weaken ℝ _ q34 1 3 rfl (Cash.L.refute _ _ q75)
                                  have q77 := fun (q49 : Cash.L.D q50 3) => Cash.L.orClash _ _ _ _ q58 q76 q49
                                  have q78 := @Cash.L.unpackD ℝ q5 q50 Cash.Proof.Kind.eq (Cash.L.refute _ _ q77)
                                  have q79 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg q34) 1 Cash.Proof.eps)
                                  have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q79 (@Eq.refl Bool true)
                                  have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                  have q82 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)
                                  have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q82 rfl
                                  have q84 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q34) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                    (log q3⁻¹) 1 Cash.Proof.eps)))
                                  have q85 := Cash.Proof.mulL _ _ _ _ _ _ q80 (Cash.Proof.mulL _ _ _ _ _ _ q81 q83 q53) q84
                                  have q86 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q86
                                  have q88 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q89 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹)) q88
                                  have q90 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps))
                                  have q91 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q87 q89 q90) (And.right (And.right (Cash.L.Rules.inv q3)))
                                  have q92 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ q30 _ _ _ q55 q27 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.packD _ _ q91)
                                  have q93 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)) q30) Cash.Proof.Kind.eq q92
                                  have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q82 rfl
                                  have q95 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)
                                  have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q95 rfl
                                  have q97 := Cash.Proof.mulL _ _ _ _ _ _ q94 q96 (@Cash.Proof.aj ℝ _ _ _)
                                  have q98 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))
                                  have q99 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))
                                  have q100 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q88 q98) q99
                                  have q101 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q34) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                    (log q3) 1 Cash.Proof.eps)))
                                  have q102 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q78 q85) (Cash.Proof.heqMul _ _ _ q93 q97) (Cash.Proof.left1 _ _ _ _ _ q100 q101)
                                  have q105 := fun (q1 : ¬q2 / q3 ≤ 1) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 (Cash.Proof.negLE _ _ _ q1) :); have q45 := (Cash.L.negD _ _ 2 (@Cash.Proof.both ℝ _ _ _ _ q34 _ _ _ q9
                                    (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.negD _ _ 1 q44 (Cash.L.packD _ _ q42)) :); have q47 := (fun (q32 : Cash.L.D q35 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                    (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q34) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q36 (@Cash.Proof.azr ℝ q5 q35) _ 1 1 _ (@Cash.L.topD ℝ q5 q34) q8 q45 q32 rfl :);
                                    have q48 := (@Cash.L.unpackD ℝ q5 q35 Cash.Proof.Kind.gt (Cash.L.refute _ _ q47) :); have q103 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q48 q102 (@Cash.Proof.right0 ℝ _ _ _ q35 _ _
                                    (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); have q104 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q103 (@Cash.Proof.both ℝ _ q29 q30 _ _ _ _ _ q54 q86
                                    (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q104 :)
                                  exact Classical.byContradiction q105)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast s.m
   let q3 : ℝ := Nat.cast s.L
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 7)
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 := Cash.Proof.pre ε 1 Cash.Proof.eps
   have q7 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
   have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 8) (@Cash.Proof.normAtom ℝ q5 ε) q7
   let q9 := Cash.Proof.pre (Wing.p t) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q11 := Cash.Proof.pre (Wing.p s) 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.both _ _ _ _ _ _ _ q10 q12 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q13
   have q15 := Cash.Proof.normSub _ _ _ _ _ q8 q14 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (price g)
   let q18 := q3⁻¹
   let q19 := Cash.Proof.pre q2 1 (Cash.Proof.pre q18 1 q11)
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q22 := Cash.Proof.node q20 q21
   let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   let q24 := Cash.Proof.pre q2 1 (Cash.Proof.pre q18 1 q9)
   let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
   let q26 := Cash.Proof.node q23 q25
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ q9 _ 1 (@Cash.Proof.preL ℝ _ q18 _ q9 q9 1 (@Cash.Proof.epsL ℝ _ q9))) rfl
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ q11 _ 1 (@Cash.Proof.preL ℝ _ q18 _ q11 q11 1 (@Cash.Proof.epsL ℝ _ q11))) rfl
   have q29 := Cash.Proof.mulR _ _ _ _ _ _ q27 q28 (@Cash.Proof.ajs ℝ q5 q25 q20)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q9) rfl
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q11) rfl
   have q32 := Cash.Proof.mulR _ _ _ _ _ _ q30 q31 (@Cash.Proof.aj ℝ q5 q21 q23)
   have q33 := @Cash.Proof.both ℝ _ q21 q23 q20 q25 q22 q26 (Cash.Proof.node q22 q26) (@Cash.Proof.ajs ℝ q5 q21 q20) (@Cash.Proof.aj ℝ q5 q23 q25) (@Cash.Proof.aj ℝ q5 q22 q26)
   let q34 := Cash.Proof.pre q18 1 Cash.Proof.eps
   have q35 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q34)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
   have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q18) q36
   let q38 := Cash.Proof.pre q2 1 q34
   have q39 := @Cash.Proof.cLeaf ℝ q5 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q40 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 q3) q37) q39
   have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q40 (@Cash.Proof.aj ℝ _ _ _)
   have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 r
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 q34 q9 _ 1 (@Cash.Proof.preL ℝ _ q18 _ q9 q9 1 (@Cash.Proof.epsL ℝ q5 q9))) rfl
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 q34 q11 _ 1 (@Cash.Proof.preL ℝ _ q18 _ q11 q11 1 (@Cash.Proof.epsL ℝ q5 q11))) rfl
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   have q48 := Cash.Proof.mulR _ _ _ _ _ _ q44 q45 (@Cash.Proof.ajs ℝ q5 q46 q47)
   let q51 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
   have q53 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q54 := Cash.Proof.left0 _ _ _ _ _ q53 (@Cash.Proof.azl ℝ q5 q52)
   have q55 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
   have q56 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q56
   have q58 := @Cash.Proof.ajs ℝ q5 q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q57 q58
   have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 (And.left (mL s))
   have q61 := @Cash.Proof.cLeaf ℝ q5 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := Cash.Proof.both _ _ _ _ _ _ _ q53 q61 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q63 := @Cash.Proof.cLeaf ℝ q5 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q64 := Cash.Proof.both _ _ _ _ _ _ _ q56 q63 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q65 := Cash.L.negD _ _ 6 q64 (Cash.L.negD _ _ 5 q62 (Cash.L.packD _ _ q60))
   have q67 := fun (q50 : Cash.L.D q52 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q52) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q54 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q50 q55 q65
     (@Cash.L.topD ℝ _ _) rfl
   have q69 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
   let q75 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q76 := @Cash.Proof.cLeaf ℝ q5 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q76
   have q78 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
   have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q77 q78
   have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 q2 _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normNeg ℝ _ q2 q52 _ (@Cash.Proof.normAtom ℝ q5 q2) q61) (@Cash.Proof.aj ℝ _ _ _)) (And.left
     (And.right (mL s)))
   have q83 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ q52 _ _ _ q76 q63 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.packD _ _ q82)
   have q84 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))
   have q85 := @Cash.Proof.cLeaf ℝ q5 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q86 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q75) q52 (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) Cash.Proof.z q52 q85 (@Cash.Proof.azl ℝ q5 q52)
   have q87 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q52) 1 Cash.Proof.eps)
   have q89 := Cash.Proof.left1 _ _ _ _ _ q87 (@Cash.Proof.azr ℝ q5 q88)
   have q90 := @Cash.L.topD ℝ q5 (Cash.Proof.node q88 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)))
   have q92 := fun (q81 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q52) q84 q86 q89 _ _ 6 _ (Cash.L.refute _ _ q67) q81 q83 q90 (@Eq.refl Bool true)
   have q94 := fun (q74 : q3 ≤ 0) => have q80 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q79 q74 :); have q93 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q80) (Cash.L.negD _ _ _ q76 (Cash.L.refute _ _ q92)) :); (Cash.L.botD _ q93 :)
   have q95 := fun (q68 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) 6) => have q73 := (fun (q70 : 0 < q18) => have q71 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q18 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q18)
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q70 :); have q72 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q71) q68 :); (Cash.L.botD _ q72 :) :);
     (Or.elim (And.left q69) q73 q94 :)
   have q97 := fun (q49 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) 6) => Cash.L.Product.conflict _ _ _ q36 _ _ _ (Cash.L.refute _ _ q67) (Cash.L.refute _ _ q95) q49 rfl
   have q98 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q99 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := Cash.Proof.both _ _ _ _ _ _ _ q98 q99 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q101 (@Cash.Proof.azr ℝ q5 q102)
   have q104 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q103 (pos g)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
   have q106 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q104)) (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) q105
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 q34 q11 _ 1 (@Cash.Proof.preL ℝ _ q18 _ q11 q11 1 (@Cash.Proof.epsL ℝ q5 q11))) rfl
   have q108 := @Cash.Proof.normMul ℝ _ (q2 / q3) (Wing.p s) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) q20 (Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 q3) q37) (@Cash.Proof.normAtom ℝ q5 (Wing.p s)) q107
   have q109 := Cash.Proof.normAdd _ _ _ _ _ q108 (@Cash.Proof.normAtom ℝ q5 ε) (@Cash.Proof.aj ℝ q5 q20 q102)
   have q110 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q111 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ q21 q46 (Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 q3) q37) (@Cash.Proof.normAtom ℝ _ _) q44) q110
   have q112 := @Cash.Proof.aj ℝ q5 q20 (Cash.Proof.node q102 q25)
   have q113 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q102 q25) q112
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
   have q115 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 9) (@Cash.Proof.normAtom ℝ q5 ε) q114
   have q116 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨9, 0, 0⟩) (⟨0, 9, 0⟩) rfl
   have q117 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 9, 0⟩) (⟨0, 8, 0⟩) rfl
   have q118 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 8, 0⟩ q6) q25
   have q119 := @Cash.Proof.left0 ℝ _ q102 q25 (Cash.Proof.leaf ⟨0, 9, 0⟩ q6) (Cash.Proof.leaf ⟨0, 8, 0⟩ q6) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ q6) q25) q117 q118
   have q120 := @Cash.Proof.aj ℝ q5 q20 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ q6) q25)
   have q121 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q109 q111 q113) (Cash.Proof.normNeg _ _ _ q115 q116) (Cash.Proof.left1 _ _ _ _ _ q119 q120)
   have q129 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q130 := Cash.Proof.both _ _ _ _ _ _ _ q98 q129 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q131 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q132 := Cash.Proof.both _ _ _ _ _ _ _ q131 q99 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q133 := @Cash.Proof.both ℝ _ q22 q26 (Cash.Proof.node q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) q46) Cash.Proof.z Cash.Proof.z Cash.Proof.z q130 q132 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q137 := fun (q1 : ¬q2 / q3 * Wing.p s + ε - q2 / q3 * Wing.p t ≤ 9 * ε) => have q122 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q121 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q123 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q106 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q122)) (@Cash.Proof.right1 ℝ _ q20 _ _ q25 _ (@Cash.Proof.right0 ℝ _ _ q25 _ _ q25 (@Cash.Proof.cLeaf ℝ _ q6 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ q25)) (@Cash.Proof.aj ℝ _ q20 q25)) :); have q124 := (@Cash.L.negD ℝ _ (Cash.Proof.node q20 q25) (Cash.Proof.node q47 q46) 1 q100 (Cash.L.packD _ Cash.Proof.Kind.gt q123) :); have q126 := (fun (q43 : Cash.L.D
     (Cash.Proof.node q21 q23) 5) => Cash.L.Product.conflict _ _ _ q48 _ _ 2 (Cash.L.refute _ _ q97) q43 q124 rfl :); have q128 := (fun (q17 : Cash.L.D (Cash.Proof.node q22 q26) 1) => Cash.L.Product.conflict _ _ _
     (Cash.Proof.mulL _ _ _ _ _ _ q32 q29 q33) 5 _ _ (Cash.L.packD _ _ q42) (Cash.L.refute _ _ q126) q17 rfl :); have q134 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.node q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) q46)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q133 (Cash.L.refute _ _ q128)) :); have q135 := (Cash.Proof.hadd _ _ _ _ _ q134 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q122))
     (@Cash.Proof.both ℝ _ _ _ q20 _ _ _ _ (@Cash.Proof.left0 ℝ _ q47 _ q20 _ _ (@Cash.Proof.cLeaf ℝ _ q19 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ q46 _ q25 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) q110
     (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q136 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q16)) q135 (@Cash.Proof.both ℝ _ q21 _ _ _ _ _ _ q129
     (@Cash.Proof.both ℝ _ _ q23 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q6 _ _ (@Eq.refl Bool true)) q131 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q136 :)
   exact Classical.byContradiction q137)

theorem delay_nonneg (d : 1 ≤ D) : 0 ≤ delay t D ε := by
  unfold delay
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : ℝ := 2 * Nat.cast t.L
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 : ℝ := Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps
   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   have q10 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q11 := Cash.Proof.left0 _ _ _ _ _ q10 (@Cash.Proof.azl ℝ q5 q7)
   have q12 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
   have q15 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast t.L)) q15
   have q17 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q16 q17
   have q22 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 ε))
   have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q25 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps))
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (ε⁻¹)) q24 q25
   let q31 := Cash.Proof.pre ε 1 Cash.Proof.eps
   have q32 := @Cash.Proof.cLeaf ℝ q5 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q32
   have q34 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
   have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q33 q34
   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q38 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
   have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q37 q38
   have q40 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (pos g)
   have q42 := fun (q30 : ε ≤ 0) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 q30 :); have q41 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q36) (Cash.L.negD _ _ 1 q32 (Cash.L.packD _ _ q40)) :); (Cash.L.botD _ q41 :)
   have q43 := fun (q21 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps)) 6) => have q29 := (fun (q23 : 0 < ε⁻¹) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 q23 :);
     have q28 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q27) q21 :); (Cash.L.botD _ q28 :) :); (Or.elim (And.left q22) q29 q42 :)
   let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.L) 1 (Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps))
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
   have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (Nat.cast t.L)) q46
   have q48 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast t.L) _ _ _ 1 q48) rfl
   have q50 := Cash.Proof.normMul _ _ _ _ _ q47 (@Cash.Proof.normAtom ℝ q5 (ε⁻¹)) q49
   have q51 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q3 ε) q50) (@Cash.Proof.normAtom ℝ _ _)
   let q53 := Cash.Proof.pre (log (q3 / ε)) 1 Cash.Proof.eps
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)
   have q56 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q53)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
   have q58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 D) (@Cash.Proof.normAtom ℝ q5 (log (q3 / ε))) q57
   have q59 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre D 1 q53) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q58 q59) (@Cash.Proof.azl ℝ _ _)
   have q62 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre D 1 q53) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q65 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Nat.cast t.L) 1 (Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps))
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q65 (@Eq.refl Bool true)
   have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast t.L)) q24 (@Cash.Proof.azr ℝ q5 q7)
   have q72 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q71 (@Cash.Rules.natNonneg ℝ q5 t.L)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast t.L) _ _ _ 1 q48) rfl
   have q75 := fun (q70 : Cash.L.D q45 2) => Cash.L.Product.conflict _ _ _ q73 5 _ _ (Cash.L.packD _ _ q72) (Cash.L.refute _ _ q43) q70 (@Eq.refl Bool true)
   have q83 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q83
   have q85 := @Cash.Proof.ajs ℝ q5 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast t.L)) q84 q85
   have q88 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q89 := Cash.Proof.both _ _ _ _ _ _ _ q83 q88 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q96 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
   have q97 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q98 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q99 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q100 := Cash.L.log2Upper _ _ q97 (Cash.Proof.left1 _ _ _ _ _ q98 q99)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q102 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q102 rfl
   have q104 := Cash.Proof.mulL _ _ _ _ _ _ q101 q103 (@Cash.Proof.aj ℝ _ _ _)
   have q105 := Cash.L.posScaleD _ _ _ 1 q96 q104 (Cash.L.packD _ _ q100)
   have q106 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q105
   have q107 := @Cash.Proof.hpos ℝ q5 (⟨2402265100367121, 0, 49999999⟩) rfl
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨2402265100367121, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 69314718, 0⟩) q102 rfl
   have q110 := Cash.Proof.mulL _ _ _ _ _ _ q108 q109 (@Cash.Proof.aj ℝ _ _ _)
   have q111 := @Cash.Proof.cLeaf ℝ q5 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q114 := Cash.Proof.left0 _ _ _ _ _ q10 (@Cash.Proof.azl ℝ q5 q55)
   have q115 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q116 := Cash.Proof.both _ _ _ _ _ _ _ q83 q115 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q117 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q118 := Cash.Proof.both _ _ _ _ _ _ _ q10 q117 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q119 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ D _ q55 _ _ (@Cash.Proof.normAtom ℝ q5 D) q84 (@Cash.Proof.ajs ℝ _ q55 _)) d
   have q120 := Cash.L.negD _ _ 6 q116 (Cash.L.negD _ _ 5 q118 (Cash.L.packD _ _ q119))
   have q122 := fun (q113 : Cash.L.D q55 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q55) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q114 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q113 q12 q120
     (@Cash.L.topD ℝ _ _) rfl
   have q126 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log ε) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log ε) 1 Cash.Proof.eps)
   have q129 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) (@Cash.Proof.normAtom ℝ q5 (log ε))
   have q130 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
   have q131 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q132 := @Cash.Proof.cLeaf ℝ q5 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q133 := Cash.Proof.both _ _ _ _ _ _ _ q83 q132 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q134 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ ε _ _ _ (@Cash.Proof.normOne ℝ q5) q33 (@Cash.Proof.aj ℝ _ _ _)) (small g)
   have q136 := fun (q127 : Cash.L.D q128 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q129 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q10 q130) (@Cash.Proof.azr ℝ q5 q128) 1 _ 6 _ (Cash.L.packD _ _ q40) q131
     (Cash.L.negD _ _ 5 q133 (Cash.L.packD _ _ q134)) q127 rfl
   have q137 := @Cash.L.unpackD ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ε) 1 Cash.Proof.eps)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q126 (Cash.L.refute _ _ q136))
   have q140 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log ε)) q126
   have q141 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q142 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log ε⁻¹)) q141
   have q143 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ε) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps))
   have q144 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q140 q142 q143) (And.right (And.right (Cash.L.Rules.inv ε)))
   have q145 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log ε) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q146 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q147 := Cash.Proof.both _ _ _ _ _ _ _ q145 q146 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q148 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q128 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q147 (Cash.L.packD _ _ q144))
   have q149 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
   have q150 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q151 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q152 := Cash.L.log2Lower _ _ q97 (Cash.Proof.left0 _ _ _ _ _ q150 q151)
   have q153 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q154 := Cash.Proof.both _ _ _ _ _ _ _ q150 q153 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q102 rfl
   have q157 := Cash.Proof.mulL _ _ _ _ _ _ q155 q156 (@Cash.Proof.aj ℝ _ _ _)
   have q158 := Cash.L.posScaleD _ _ _ 2 q149 q157 (Cash.L.negD _ _ 1 q154 (Cash.L.packD _ _ q152))
   have q159 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q160 := Cash.Proof.both _ _ _ _ _ _ _ q83 q159 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q161 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q160 q158)
   have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨69314719, 0, 0⟩) q102 rfl
   have q164 := Cash.Proof.mulL _ _ _ _ _ _ q162 q163 (@Cash.Proof.aj ℝ _ _ _)
   have q165 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q148 (Cash.Proof.hmul _ _ _ _ _ q161 q107 q164) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q128 _ _ _ _ (@Cash.Proof.aj ℝ _ q128 _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q167 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q6)) 1 Cash.Proof.eps
   let q168 := Cash.Proof.node (Cash.Proof.node q54 (Cash.Proof.leaf ⟨0, 1, 0⟩ q167)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps))
   have q169 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q6)
   have q170 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) (@Cash.Proof.normAtom ℝ q5 ε) (@Cash.Proof.normAtom ℝ q5 (ε⁻¹))
   have q171 := Cash.L.linkGiven _ _ _ q170 (@Cash.Proof.normAtom ℝ q5 (log ε⁻¹))
   have q172 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q167) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log ε⁻¹) 1 Cash.Proof.eps))
   have q173 := @Cash.Proof.cLeaf ℝ q5 q167 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q174 := Cash.Proof.left1 _ _ _ _ _ q173 (@Cash.Proof.azr ℝ q5 q54)
   have q175 := Cash.Proof.both _ _ _ _ _ _ _ q174 q146 (@Cash.Proof.azr ℝ q5 q54)
   have q176 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q169 q171 q51 q49 q172 q175
   let q181 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q167) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8))
   have q182 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q9
   have q183 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q184 := Cash.Proof.both _ _ _ _ _ _ _ q98 q183 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q185 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q167)
   have q186 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q97 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q169 q46 q182 (Cash.Proof.left1 _ _ _ _ _ q184 q185)
   have q191 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2402265100367121, 49999999⟩ Cash.Proof.eps) q54
   have q192 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨69314719, 0, 0⟩) (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) rfl
   have q193 := Cash.Proof.left1 _ _ _ _ _ q192 (@Cash.Proof.aj ℝ _ q128 _)
   have q194 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
   have q195 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q128 (Cash.Proof.leaf ⟨69314718, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
   have q196 := Cash.Proof.both _ _ _ _ _ _ _ q193 (Cash.Proof.right0 _ _ _ _ _ q141 q194) q195
   have q197 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2402265100367121, 49999999⟩ Cash.Proof.eps) q54) (Cash.Proof.node (Cash.Proof.node q128 (Cash.Proof.leaf ⟨69314718, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8))
   have q199 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) rfl
   have q200 := @Cash.Proof.cLeaf ℝ q5 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q201 := Cash.Proof.both _ _ _ _ _ _ _ q199 q200 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q202 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 69314718, 0⟩) (⟨69314718, 0, 0⟩) rfl
   have q203 := Cash.Proof.both _ _ _ _ _ _ _ q145 q202 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q204 := Cash.Proof.both _ _ _ _ _ _ _ q201 (Cash.Proof.right0 _ _ _ _ _ q203 q194) q194
   have q206 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q208 := fun (q1 : ¬0 ≤ D * log (q3 / ε)) => have q61 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q60 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q64 := (fun (q52 : Cash.L.D q54 4) => Cash.L.Product.conflict _ _ _
     (@Cash.Proof.mLeaf ℝ _ _ q53 _ _ _ _ (@Cash.Proof.preL ℝ _ D _ q53 q53 1 (@Cash.Proof.epsL ℝ _ q53)) rfl) _ _ 2 (@Cash.L.topD ℝ q5 q55) q52 (Cash.L.negD _ _ 1 q62 (Cash.L.packD _ _ q61)) rfl :); have q69 := (fun
     (q44 : Cash.L.D q45 4) => have q67 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q66 q44 :); (Cash.L.atZero _ _ q51 q67 (Cash.L.refute _ _ q64) :) :); have q76 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q69)
     (Cash.L.refute _ _ q75) :); have q78 := (fun (q20 : Cash.L.D q7 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q6 _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ q20
     (Cash.L.refute _ _ q43) q76 rfl :); have q79 := (@Cash.L.weaken ℝ _ q7 1 3 rfl (Cash.L.refute _ _ q78) :); have q81 := (fun (q14 : @Eq ℝ (Nat.cast t.L) 0) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 q14 :);
     have q80 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q19) (Cash.L.negD _ _ _ q15 q79) :); (Cash.L.botD _ q80 :) :); have q92 := (fun (q13 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ q6)) 1) => have q91 := (fun (q82 : @LE.le ℝ _ 1 (Nat.cast t.L)) => have q87 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q86 q82 :); have q90 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q87)
     (Cash.L.negD _ _ _ q89 q13) :); (Cash.L.botD _ q90 :) :); (Or.elim (Cash.L.Rules.natGap t.L) q81 q91 :) :); have q94 := (fun (q4 : Cash.L.D q9 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7)
     (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q11 (@Cash.Proof.azr ℝ q5 q9) _ 1 5 _ (@Cash.L.topD ℝ q5 q7) q12 (Cash.L.negD _ _ _ q89 (Cash.L.refute _ _ q92)) q4 rfl :); have q95 := (@Cash.L.unpackD ℝ q5 q9 Cash.Proof.Kind.ge
     (Cash.L.refute _ _ q94) :); have q124 := (fun (q112 : Cash.L.D q54 5) => Cash.L.Product.conflict _ _ _ q57 _ _ 2 (Cash.L.refute _ _ q122) q112 (Cash.L.negD _ _ 1 q62 (Cash.L.packD _ _ q61)) rfl :); have q125 := (@Cash.L.unpackD ℝ q5
     (Cash.Proof.leaf ⟨0, 1, 0⟩ q53) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q111 (Cash.L.refute _ _ q124)) :); have q138 := (Cash.Proof.hadd _ _ _ _ _ q125 q137 (@Cash.Proof.aj ℝ _ _ _) :);
     have q139 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q106 q107 q110) q138 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) :); have q178 := (fun (q166 : Cash.L.D q168 3) => Cash.L.orClash _ _ _ _ q176 (@Cash.L.posScaleD ℝ _ q45 _ _ 3 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q66 (@Cash.L.weaken ℝ _ q45 1 3
     (@Eq.refl Bool true) q76)) q166 :); have q179 := (@Cash.L.unpackD ℝ q5 q168 Cash.Proof.Kind.eq (Cash.L.refute _ _ q178) :); have q188 := (fun (q180 : Cash.L.D q181 3) => Cash.L.orClash _ _ _ _ q186 (@Cash.L.posScaleD ℝ _ q7 _ _ 3
     (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.mLeaf ℝ _ q6 _ q6 _ _ _ (@Cash.Proof.epsR ℝ _ q6) (@Eq.refl Bool true)) q79) q180 :); have q189 := (@Cash.L.unpackD ℝ q5 q181 Cash.Proof.Kind.eq (Cash.L.refute _ _ q188) :);
     have q190 := (Cash.Proof.hadd _ _ _ _ _ q179 q189 (@Cash.Proof.both ℝ _ _ _ _ _ q54 _ _ q174 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q54 _)) :);
     have q198 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q165 q190 (Cash.Proof.both _ _ _ _ _ _ _ q191 q196 q197) :); have q205 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q139 q198 q204 :);
     have q207 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q95 q205 q206 :); (Cash.Proof.hfalse q207 :)
   exact Classical.byContradiction q208)

set_option linter.unusedSectionVars false in
theorem eu : t.eu K N = s.low.eu K (N × Fin t.L) := by
  simp [Wing.eu,Wing.low]
  ring

theorem hu : t.hu N = s.low.hu (N × Fin t.L) := by
  simp [Wing.hu,Wing.low,g.a]


variable [Nonempty N]

theorem energy (x : Batch.On P K (N × Fin t.L)) :
    t.eu K N * x.desk.e = s.low.e x.batch := by rw [g.eu, Wing.energy]

theorem height (x : Batch.On P K (N × Fin t.L)) :
    t.hu N * x.desk.ht = s.low.h x.batch := by rw [g.hu, Wing.height]

theorem mass (y : ℝ) :
    t.eu K N * (lanes (N × Fin t.L) * (dimℚ K * y)) = y := by
  rw [g.eu,Wing.eu_mass]
  simp [Wing.low]

theorem loss :
    t.eu K N * (lanes N * (t.L * ε)) ≤ ε := by
  unfold Wing.eu
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 : ℝ := Nat.cast (Fintype.card N)
   have q3 := @NumberField.to_charZero _ _ qi2
   let q4 : ℝ := Nat.cast (finrank ℚ K)
   let q5 := q2 * q4 * Nat.cast t.L
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)
   have q10 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q11 := Cash.Proof.left0 _ _ _ _ _ q10 (@Cash.Proof.azl ℝ q7 q8)
   have q12 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
   have q13 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q13
   have q15 := @Cash.Proof.ajs ℝ q7 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q14 q15
   have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 (@deg_one _ _ qi2)
   have q18 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := Cash.Proof.both _ _ _ _ _ _ _ q10 q18 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q20 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q21 := Cash.Proof.both _ _ _ _ _ _ _ q13 q20 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q22 := Cash.L.negD _ _ 6 q21 (Cash.L.negD _ _ 5 q19 (Cash.L.packD _ _ q17))
   have q24 := fun (q6 : Cash.L.D q9 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q8) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q11 (@Cash.Proof.azr ℝ q7 q9) _ 1 5 _
     (@Cash.L.topD ℝ q7 q8) q12 q22 q6 rfl
   have q25 := @Cash.L.unpackD ℝ q7 q9 Cash.Proof.Kind.ge (Cash.L.refute _ _ q24)
   let q27 : ℝ := Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps
   let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 q27)
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps)
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)
   let q31 := Cash.Proof.pre (Cash.L.Lg q30) 1 Cash.Proof.eps
   let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
   let q33 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)) 1 Cash.Proof.eps
   let q34 := Cash.Proof.node q29 (Cash.Proof.node q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ q33))
   have q35 := Cash.Proof.preR ε _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q27)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
   have q37 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
   have q38 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
   have q39 := @Cash.Proof.cLeaf ℝ q7 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q40 := @Cash.Proof.cLeaf ℝ q7 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q42 := Cash.Proof.left1 _ _ _ _ _ q41 (@Cash.Proof.azr ℝ q7 q29)
   have q43 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q37 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q30) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q28) q36 q38 q42
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ q27 _ 1 (@Cash.Proof.preL ℝ _ q4 _ q27 q27 1 (@Cash.Proof.epsL ℝ _ q27))) rfl
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 Cash.Proof.eps))
   have q49 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (@lane_pos _ _ qi4)
   have q52 := fun (q50 : Cash.L.D q8 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q8) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q11 (@Cash.Proof.azr ℝ q7 q9) _ 1 5 _ q50 q12 q22
     (@Cash.L.topD ℝ q7 q9) rfl
   have q54 := fun (q47 : Cash.L.D q48 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ q2 _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 1 _ _ (Cash.L.packD _ _ q49) (Cash.L.refute _ _ q52) q47 rfl
   have q56 := And.left (And.right (@Cash.Rules.inv_rule ℝ q7 q5))
   let q58 := q5⁻¹
   let q59 := Cash.Proof.pre q58 1 Cash.Proof.eps
   have q60 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q58) q60
   have q62 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
   have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q61 q62
   have q66 := Cash.Proof.preR ε _ _ _ 1 (@Cash.Proof.preR ℝ _ q2 q59 q27 _ 1 (@Cash.Proof.preR ℝ _ _ q59 _ q59 1 (@Cash.Proof.epsR ℝ _ q59)))
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
   let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 (Cash.Proof.pre q2 1 q27))
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ ε _ q27 _ 1 (@Cash.Proof.preL ℝ _ q2 _ q27 q27 1 (@Cash.Proof.epsL ℝ _ q27))) rfl
   have q72 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q7 t.L)
   have q73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ε) q73 (@Cash.Proof.azr ℝ q7 q30)
   have q75 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q74 (pos g)
   have q77 := fun (q71 : Cash.L.D q28 2) => Cash.L.Product.conflict _ _ _ q36 5 1 _ (Cash.L.packD _ _ q72) (Cash.L.packD _ _ q75) q71 rfl
   have q79 := fun (q68 : Cash.L.D q69 2) => Cash.L.Product.conflict _ _ _ q70 1 _ _ (Cash.L.packD _ _ q49) (Cash.L.refute _ _ q77) q68 rfl
   let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 (Cash.Proof.pre q2 1 (Cash.Proof.pre (Nat.cast t.L) 1 q59)))
   have q82 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q83 := Cash.Proof.left1 _ _ _ _ _ q82 (@Cash.Proof.azr ℝ q7 q81)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q59) rfl
   have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.normAtom ℝ q7 q58) q84
   have q86 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 1 q5) q85) (@Cash.Proof.normMul ℝ _ q2 _ _ q28 q69 (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normMul ℝ _ _ ε _ q30 q28 (@Cash.Proof.normAtom ℝ _ _)
     (@Cash.Proof.normAtom ℝ q7 ε) q36) q70) q67
   have q87 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 ε) q87
   have q89 := @Cash.Proof.aj ℝ q7 q81 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
   let q91 := Cash.Proof.pre (Cash.L.Lg q81) 1 Cash.Proof.eps
   have q92 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q91)
   have q93 := @Cash.Proof.cLeaf ℝ q7 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := @Cash.Proof.cLeaf ℝ q7 q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q95 := Cash.Proof.both _ _ _ _ _ _ _ q93 q94 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q91
   have q97 := @Cash.L.topD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q96)
   have q105 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q4 1 Cash.Proof.eps)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q105) rfl
   have q107 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 q4) q106
   have q108 := Cash.Proof.normMul _ _ _ _ _ q107 (@Cash.Proof.normAtom ℝ q7 (Nat.cast t.L)) q46
   have q109 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q110 := Cash.Proof.normSub _ _ _ _ _ q108 q109 (@Cash.Proof.azr ℝ _ _)
   have q122 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps)
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q122 (@Eq.refl Bool true)
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q31) rfl
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q33) rfl
   have q126 := Cash.Proof.mulL _ _ _ _ _ _ q124 q125 (@Cash.Proof.aj ℝ _ _ _)
   have q127 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ q33))
   let q134 := Cash.Proof.pre (Cash.L.Lg q69) 1 Cash.Proof.eps
   let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps)
   let q136 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q134) (Cash.Proof.node q96 q135)
   have q137 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q5 q5 _ _ q108 q108 (@Cash.Proof.normAtom ℝ q7 q58)) (@Cash.Proof.normAtom ℝ _ _)
   have q138 := @Cash.Proof.ajs ℝ q7 q135 (Cash.Proof.leaf ⟨1, 0, 0⟩ q134)
   have q139 := @Cash.Proof.cLeaf ℝ q7 q134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q140 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q91)
   have q142 := Cash.Proof.both _ _ _ _ _ _ _ q139 (Cash.Proof.left1 _ _ _ _ _ q140 q141) q92
   have q143 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q137 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q69) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q81) q67 q138 q142
   have q145 := @Cash.Proof.cLeaf ℝ q7 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q146 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q147 := Cash.Proof.both _ _ _ _ _ _ _ q94 q146 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q148 := Cash.Proof.both _ _ _ _ _ _ _ q145 q147 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q153 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.leaf ⟨1, 0, 0⟩ q134)
   have q154 := @Cash.Proof.azl ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q134) (Cash.Proof.leaf ⟨1, 0, 0⟩ q33))
   have q155 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q134) (Cash.Proof.leaf ⟨1, 0, 0⟩ q33))
   have q156 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q93 q153 q154) q155
   have q157 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q134) (Cash.Proof.leaf ⟨1, 0, 0⟩ q33))) q135
   let q160 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps)
   let q161 := Cash.Proof.node (Cash.Proof.node q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q134)) q160
   have q162 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q163 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q164 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q134)
   have q165 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q166 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q134)
   have q167 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q163 q164) q165 q166
   have q168 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q162 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q28) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q69) q70 (@Cash.Proof.ajs ℝ q7 q160 q29) q167
   have q173 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q174 := Cash.Proof.both _ _ _ _ _ _ _ q173 q139 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q175 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q176 := Cash.Proof.both _ _ _ _ _ _ _ q174 q175 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q181 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
   let q182 := Cash.Proof.pre (Cash.L.Lg q48) 1 Cash.Proof.eps
   let q183 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q181) (Cash.Proof.leaf ⟨1, 0, 0⟩ q182))
   have q184 := Cash.L.linkGiven _ _ _ q108 (@Cash.Proof.normAtom ℝ _ _)
   have q185 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q182) (Cash.Proof.leaf ⟨1, 0, 0⟩ q33)
   have q186 := @Cash.Proof.cLeaf ℝ q7 q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q187 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q181)
   have q188 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q181)
   have q189 := Cash.Proof.both _ _ _ _ _ _ _ q40 (Cash.Proof.left1 _ _ _ _ _ q186 q187) q188
   have q190 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q48) q37 q184 q46 q185 q189
   have q191 := @Cash.Proof.cLeaf ℝ q7 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q192 := @Cash.Proof.cLeaf ℝ q7 q181 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q193 := @Cash.Proof.cLeaf ℝ q7 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q194 := Cash.Proof.both _ _ _ _ _ _ _ q192 q193 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q195 := Cash.Proof.both _ _ _ _ _ _ _ q191 q194 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q33) rfl
   have q200 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q181) rfl
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q182) rfl
   have q202 := Cash.Proof.mulL _ _ _ _ _ _ q200 q201 (@Cash.Proof.aj ℝ _ _ _)
   have q203 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q181) (Cash.Proof.leaf ⟨0, 1, 0⟩ q182))
   have q206 := @Cash.Proof.cLeaf ℝ q7 q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q207 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q206
   have q208 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q146
   have q209 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q181) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps))
   have q210 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q207 q208 q209) (And.right (And.right (Cash.L.Rules.inv q5)))
   have q211 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ q135 _ _ _ q192 q140 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (Cash.L.packD _ _ q210)
   have q212 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q181) q135) Cash.Proof.Kind.eq q211
   have q213 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q181) rfl
   have q214 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps)
   have q215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q214 (@Eq.refl Bool true)
   have q216 := Cash.Proof.heqMul _ _ _ q212 (Cash.Proof.mulL _ _ _ _ _ _ q213 q215 q209)
   let q218 := Cash.Proof.node q9 (Cash.Proof.node q160 (Cash.Proof.leaf ⟨0, 1, 0⟩ q182))
   have q219 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q220 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q182)
   have q221 := Cash.Proof.both _ _ _ _ _ _ _ q219 (Cash.Proof.left0 _ _ _ _ _ q165 q220) q220
   have q222 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q162 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q48) q106 (@Cash.Proof.ajs ℝ q7 q160 q9) q221
   have q223 := @Cash.L.weaken ℝ _ q48 1 3 rfl (Cash.L.refute _ _ q54)
   have q225 := fun (q217 : Cash.L.D q218 3) => Cash.L.orClash _ _ _ _ q222 q223 (@Cash.L.negD ℝ _ q218 _ 3 (@Cash.Proof.both ℝ _ q9 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.both ℝ _ q160 _ _ _ _ _ _ q175 q186 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) q217)
   have q226 := @Cash.L.unpackD ℝ q7 q218 Cash.Proof.Kind.eq (Cash.L.refute _ _ q225)
   have q227 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)
   have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q227 (@Eq.refl Bool true)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q182) rfl
   have q230 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps)
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q230 (@Eq.refl Bool true)
   have q232 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q182)
   have q233 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q182))
   have q234 := Cash.Proof.mulL _ _ _ _ _ _ q228 (Cash.Proof.mulL _ _ _ _ _ _ q231 q229 q232) q233
   have q235 := Cash.Proof.hadd _ _ _ _ _ q216 (Cash.Proof.heqMul _ _ _ q226 q234) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q236 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps))
   have q237 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q134) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)))
   have q238 := @Cash.Proof.aj ℝ q7 q29 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q134) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps))))
   have q239 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q236 q237) q238
   have q240 := Cash.Proof.both _ _ _ _ _ _ _ q175 q206 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q241 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps))
   have q242 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps))
   have q243 := Cash.Proof.both _ _ _ _ _ _ _ q240 (Cash.Proof.right1 _ _ _ _ _ q186 q241) q242
   have q244 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q29 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q134) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)))))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps))
   have q246 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps))
   have q247 := Cash.Proof.both _ _ _ _ _ _ _ q145 (Cash.Proof.right0 _ _ _ _ _ q191 q246) q246
   have q248 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q163 q247 q246) q146 (@Cash.Proof.azr ℝ _ _)
   have q251 := fun (q1 : ¬1 / q5 * (q2 * (Nat.cast t.L * ε)) ≤ ε) => have q90 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q86 q88 q89) (@Cash.Proof.negLE ℝ _ _ ε q1) :); have q99 := (fun
     (q80 : Cash.L.D q81 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q81) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q30) q83 (Cash.Proof.left0 _ _ _ _ _ q39 q92) _ 1 1 7 q80
     (Cash.L.packD _ _ q75) (Cash.L.packD _ _ q90) (Cash.L.negD _ _ _ q95 q97) (@Eq.refl Bool true) :); have q101 := (fun (q65 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) 6) => Cash.L.Product.conflict _ _ _ q67 _ _ _ q65
     (Cash.L.refute _ _ q79) (Cash.L.refute _ _ q99) rfl :); have q103 := (fun (q57 : q58 ≤ 0) => have q64 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 q57 :); have q102 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q64)
     (Cash.L.negD _ _ _ q60 (Cash.L.refute _ _ q101)) :); (Cash.L.botD _ q102 :) :); have q114 := (fun (q55 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 q27))) 6) => have q113 := (fun (q104 : 0 < q5) =>
     have q111 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q110 q104 :); have q112 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q111) q55 :); (Cash.L.botD _ q112 :) :); (Or.elim q56 q103 q113 :) :); have q116 := (fun (q45 : Cash.L.D
     (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) 6) => Cash.L.Product.conflict _ _ _ q46 _ _ _ (Cash.L.refute _ _ q54) q45 (Cash.L.refute _ _ q114) rfl :); have q118 := (fun (q44 : Cash.L.D q28 6) => Cash.L.Product.conflict _ _ _ q36 _ 1 _
     (Cash.L.refute _ _ q116) (Cash.L.packD _ _ q75) q44 rfl :); have q119 := (@Cash.L.weaken ℝ _ q28 1 3 rfl (Cash.L.refute _ _ q118) :); have q120 := (fun (q26 : Cash.L.D q34 3) => Cash.L.orClash _ _ _ _ q43 q119 q26 :);
     have q121 := (@Cash.L.unpackD ℝ q7 q34 Cash.Proof.Kind.eq (Cash.L.refute _ _ q120) :); have q128 := (Cash.Proof.heqMul _ _ _ q121 (Cash.Proof.mulL _ _ _ _ _ _ q123 q126 q127) :); have q131 := (fun (q129 : Cash.L.D (Cash.Proof.node
     (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q96) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q81) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q30) q83 (Cash.Proof.left0 _ _ _ _ _ q39 q92) _ 1 1 6
     (@Cash.L.topD ℝ q7 q81) (Cash.L.packD _ _ q75) (Cash.L.packD _ _ q90) (@Cash.L.negD ℝ _ _ _ 5 q95 q129) rfl :); have q132 := (@Cash.L.unpackD ℝ q7 (Cash.Proof.node q32 (Cash.Proof.leaf ⟨1, 0, 0⟩ q91)) Cash.Proof.Kind.gt
     (Cash.L.negD _ _ _ q95 (Cash.L.refute _ _ q131)) :); have q144 := (@Cash.L.weaken ℝ _ q81 1 3 rfl (Cash.L.refute _ _ q99) :); have q150 := (fun (q133 : Cash.L.D q136 3) => Cash.L.orClash _ _ _ _ q143 q144
     (Cash.L.negD _ _ _ q148 q133) :); have q151 := (@Cash.L.unpackD ℝ q7 q136 Cash.Proof.Kind.eq (Cash.L.refute _ _ q150) :); have q152 := (Cash.Proof.hadd _ _ _ _ _ q132 q151 (@Cash.Proof.both ℝ _ q32 _ _ _ _ q135 _
     (@Cash.Proof.aj ℝ _ q32 _) (@Cash.Proof.right0 ℝ _ q96 q135 _ _ q135 (@Cash.Proof.cLeaf ℝ _ q91 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q135)) (@Cash.Proof.aj ℝ _ _ q135)) :);
     have q158 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q128 q152 (Cash.Proof.right0 _ _ _ _ _ q156 q157) :); have q171 := (fun (q169 : Cash.L.D q69 6) => Cash.L.Product.conflict _ _ _ q70 1 _ _ (Cash.L.packD _ _ q49)
     (Cash.L.refute _ _ q118) q169 rfl :); have q172 := (@Cash.L.weaken ℝ _ q69 1 3 rfl (Cash.L.refute _ _ q171) :); have q178 := (fun (q159 : Cash.L.D q161 3) => Cash.L.orClash _ _ _ _ q168 q172 (Cash.L.negD _ _ _ q176 q159) :);
     have q179 := (@Cash.L.unpackD ℝ q7 q161 Cash.Proof.Kind.eq (Cash.L.refute _ _ q178) :); have q197 := (fun (q180 : Cash.L.D q183 3) => Cash.L.orClash _ _ _ _ q190 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q114))
     (Cash.L.negD _ _ _ q195 q180) :); have q198 := (@Cash.L.unpackD ℝ q7 q183 Cash.Proof.Kind.eq (Cash.L.refute _ _ q197) :); have q204 := (Cash.Proof.heqMul _ _ _ q198 (Cash.Proof.mulL _ _ _ _ _ _ q199 q202 q203) :);
     have q205 := (Cash.Proof.hadd _ _ _ _ _ q179 q204 (@Cash.Proof.both ℝ _ _ q160 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q29 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q29 _)) (@Cash.Proof.right0 ℝ _ _ _ q160 _ _
     (@Cash.Proof.aj ℝ _ q160 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q245 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q205 q235 (Cash.Proof.both _ _ _ _ _ _ _ q239 q243 q244) :);
     have q249 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q158 q245 q248 :); have q250 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q249 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :);
     (Cash.Proof.hfalse q250 :)
   exact Classical.byContradiction q251)

end Gap

variable [Laws P]

/-- Gate run on the pair of the low desk z and filler f. -/
structure Seeder (ι : K →+* F) (t s : Wing) (D ε v : ℝ)
    (z f : Batch.On P K (N × Fin t.L)) where
  β : Type
  y : Desk P β
  p : β → z.α × f.α
  Y : β → N → 𝓞 K
  up : Encoder.Upgrade (z.desk.pair f.desk) y p (lanes N * (t.L * ε))
  tag : Mark ι t.high t.m y Y
  cube : Cubic (t.L*v + t.L * delay t D ε) Y
  free : Encoder.Free y (Test.exact 10 (f.signal ∘ Prod.snd ∘ p) +
    Test.exact (10-s.p) (z.signal ∘ Prod.fst ∘ p)) Y (10 - (s.q + ε))
  decode (k : Desk P β) : y.Carries id k id →
    k.Vanish ((z.signal ∘ Prod.fst - f.signal ∘ Prod.snd) ∘ p) → k.Vanish Y →
    k.e = 0

theorem exact_via (X : α → A) (e : A → B) (d : ℝ) :
    Test.exact d (e ∘ X) ≤ (Test.exact d X : Exact α) :=
  Test.exact_le.mpr fun _ _ a => congrArg e (a.eq le_rfl)

omit [Laws P] in
theorem free_weaken {x : Desk P α} {Y : α → A} {t u : Exact α} {d : ℝ}
    (h : Encoder.Free x t Y d) (e : t ≤ u) :
    Encoder.Free x u Y d :=
  fun z f c k b => h z f c k ((Test.pull_mono e _).trans b)


open Function (curry curry_injective)

theorem Gap.seed [Nonempty N] [Spectrum.WAPI] [IsGalois ℚ K]
    (g : Gap t s ε) (gate : Encoder.SeedGate P ι D) (p : 0 ≤ v)
    {z f : Batch.On P K (N × Fin t.L)}
    (zf : s.low.Fly ι v z.batch) (ff : Cubic v f.signal) :
    Nonempty (Seeder ι t s D ε v z f) := by
  let x := z.desk.pair f.desk
  let X := curry ∘ z.signal ∘ Prod.fst (β := f.α)
  let R := curry ∘ f.signal ∘ Prod.snd (α := z.α)
  have inj : Function.Injective (fun a => (X a,R a)) := by
    intro a b e
    exact Prod.ext (z.inj (curry_injective (Prod.mk.inj e).1))
      (f.inj (curry_injective (Prod.mk.inj e).2))
  have m : Mark ι s.b 1 z.desk z.signal := by
    rw [←s.low_high]; exact zf.marked
  obtain ⟨β,y,r,Y,up,tag,cube,free,dec⟩ := gate _ _ _ t.scale _ _ t.fit
    (g.a.symm ▸ s.fit) ε g.pos g.small g.left g.right x X R inj
    (fun i j => m.holds (Holds.fst ..) (i,j)) v p
    (fun _ i j => zf.cubic _ (i,j)) (fun _ i j => ff _ (i,j))
  refine ⟨β,y,r,Y,up,tag,cube,?_,?_⟩
  · rw [add_comm,Wing.q,Wing.p,←g.a,←g.m,←g.L]
    exact free_weaken free (add_le_add (exact_via _ curry _) (exact_via _ curry _))
  · exact fun k c h => dec k c (h.comp curry)

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
