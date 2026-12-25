-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Sink
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Seed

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

/-- The shape used for coarse analysis. -/
structure Shape (k : Kite) (t : ℝ) : Prop where
  large : 10 ≤ t
  left : k.base.high.a = exp t
  right : k.base.high.b = 1.5 * exp t
  width : k.r = exp (-4*t)

theorem Wing.Narrow.price_eq {w : Wing} (n : w.Narrow) :
    w.p = w.high.a * w.high.mu := by
  have l : 0 < (w.L:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                              let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                              have q4 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                              have q5 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q5
                              have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast w.m)) q6 (@Cash.Proof.ajs ℝ _ _ _)
                              have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (And.left (mL w))
                              have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast w.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                              have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast w.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q13 := Cash.Proof.both _ _ _ _ _ _ _ q5 q12 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                              have q14 := Cash.L.negD _ _ 6 q13 (Cash.L.negD _ _ 5 q11 (Cash.L.packD _ _ q8))
                              have q16 := fun (q2 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast w.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q4 q14 (@Cash.L.topD ℝ _ _) rfl
                              have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 w.L)
                              have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast w.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast w.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast w.L)) q19
                              have q21 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast w.L) 1 Cash.Proof.eps))
                              have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 q21
                              have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast w.L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3
                                (Nat.cast w.m)) q10) (@Cash.Proof.ajs ℝ _ _ _)) (Lm w)
                              have q26 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q25)
                              have q27 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast w.m) 1 Cash.Proof.eps))
                              have q28 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast w.L) 1 Cash.Proof.eps))
                              have q29 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast w.m) 1 Cash.Proof.eps))
                              have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast w.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q31 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast w.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                              have q32 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast w.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q33 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast w.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                              have q35 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast w.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast w.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                              have q37 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast w.L))) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (Cash.Proof.negLT _ _ _ q1) :); have q24 := (Cash.L.intersect _ 5 6
                                (Cash.L.packD _ _ q17) (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q23)) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q27 q28 (Cash.Proof.left1 _ _ _ _ _ q18 q29) (Cash.Proof.left0 _ _ _ _ _ q30 q31) _ _ 6 7
                                                                                                             (Cash.L.refute _ _ q16) q24 q26 (Cash.L.negD _ _ _ q34 q35) (@Eq.refl Bool true) :)
                              exact Classical.byContradiction q37)
  rw [p,n.high_a,Wing.high_mu]
  field_simp

theorem shape {t : ℝ} (ht : 10 ≤ t) {m : ℕ} (p : 0 < m) (dy : ∃ j : ℕ, m = 2^j) :
    ∃ k : Kite, Shape k t ∧ k.base.m = m ∧ k.base.L = m := by
  let b : Band := ⟨exp t, 1.5 * exp t, exp_pos _, by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                      have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      let q4 := Cash.Proof.pre (rexp t) 1 Cash.Proof.eps
                                                      have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                      have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp t)) q3 q5
                                                      have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (And.left (Cash.L.Rules.exp t))
                                                      have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                                      have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                      have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                      have q11 := @Cash.Rules.div_rule ℝ q2 (Nat.cast 15) ((10 ^ 1 : ℝ) :)
                                                      have q12 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                                                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                      have q14 := Cash.Proof.mLeaf _ _ _ (⟨15, 0, 0⟩) (⟨1, 0, 9⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                      have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 15) (Cash.Proof.invConst _ _ _ q12 q13) q14
                                                      have q16 := Eq.trans (@Cash.Rules.decimalNeg ℝ q2 15 1) (Eq.trans q11 q15)
                                                      have q17 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 q4) rfl
                                                      have q18 := Cash.Proof.normMul _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q2 (rexp t)) q17
                                                      have q19 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                                      have q20 := @Cash.Proof.aLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 3, 1⟩) (⟨0, 1, 1⟩) rfl
                                                      have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp t)) (Cash.Proof.normNeg _ _ _ q18 q19) q20
                                                      have q25 := fun (q1 : ¬rexp t < 1.5 * rexp t) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q23 := (Cash.L.posScaleD _ _ _ 6
                                                        (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q8 (Cash.L.negD _ _ 5 q9 (Cash.L.packD _ _ q22)) :); (Cash.L.botD _ (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q7) q23) :)
                                                      exact Classical.byContradiction q25)⟩
  have short : b.b ≤ (3/2)*b.a := by unfold b; dsimp; (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       have q6 := fun (q1 : ¬1.5 * rexp t ≤ 3 / 2 * rexp t) => have q4 : ((3 / 2 * rexp t) : ℝ) < (1.5 * rexp t) := ((by exact_mod_cast (not_le.mp q1)) :);
                                                         (lt_irrefl _ (by linear_combination q4 : (0 : ℝ) < 0) :)
                                                       exact Classical.byContradiction q6)
  obtain ⟨w,n,e,l,h⟩ := Wing.make b short p dy le_rfl (by omega)
  have price : w.p = 1/3 := by
    rw [n.price_eq,h,Band.mu]
    dsimp [b]
    field_simp; ring
  exact ⟨⟨w,n.left,n.short,exp (-4*t),exp_pos _,by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                    let q3 := rexp (-4 * t)
                                                    have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                    let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                    have q6 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                    have q7 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                    have q8 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                    have q9 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q8 rfl
                                                    have q10 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                    have q11 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q10 rfl
                                                    have q12 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                                    have q13 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q14 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q9 q11 (Cash.Proof.left1 _ _ _ _ _ q12 q13)
                                                      (@Eq.refl Bool true)
                                                    have q15 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                    have q16 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 193493⟩) (⟨1, 0, 0⟩) q15 rfl
                                                    have q17 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                    have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193493⟩) (⟨0, 83333, 193493⟩) q17 rfl
                                                    have q19 := Cash.Proof.mulL _ _ _ _ _ _ q16 q18 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q20 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 193493⟩) rfl) q19 (Cash.L.packD _ _ q14)
                                                    have q21 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                      ⟨0, 83333, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q20
                                                    have q22 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                                    have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q24 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                    have q25 := Cash.L.log2Upper _ _ q7 (Cash.Proof.left1 _ _ _ _ _ q23 q24)
                                                    have q26 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q15 rfl
                                                    have q28 := Cash.Proof.mulL _ _ _ _ _ _ q26 q27 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q29 := Cash.L.posScaleD _ _ _ 1 q22 q28 (Cash.L.packD _ _ q25)
                                                    have q30 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q29
                                                    have q31 := @Cash.Proof.hpos ℝ q5 (⟨1071883510787653949107876547, 0, 4837349999999999999⟩) rfl
                                                    have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1071883510787653949107876547, 0, 4837349999999999999⟩) (⟨1071883510787653949107876547, 0, 4837349999999999999⟩)
                                                      (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1071883510787653949107876547, 0, 4837349999999999999⟩) (⟨0, 15464010043633790813, 48373499999⟩) q15 rfl
                                                    have q34 := Cash.Proof.mulL _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q35 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    let q36 := Cash.Proof.pre t 1 Cash.Proof.eps
                                                    have q37 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                                    have q38 := Cash.Proof.both _ _ _ _ _ _ _ q35 q37 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q39 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                    have q40 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q42 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                    have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 10) q42
                                                    have q44 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                                    have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q43 q44
                                                    have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 ht
                                                    have q47 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
                                                    have q49 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q36)
                                                    have q50 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q47 q48 q49) (Cash.L.negD _ _ 5 q41 (Cash.L.packD _ _ q46))
                                                    have q51 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q36)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q38 q50)
                                                    have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨416665, 0, 96746⟩) (⟨0, 416665, 96746⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨416665, 0, 96746⟩) (⟨83333, 0, 193493⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
                                                    have q54 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 416665, 96746⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ q36)
                                                    have q55 := Cash.Proof.hmul _ _ _ _ _ q51 (@Cash.Proof.hpos ℝ q5 (⟨416665, 0, 96746⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q52 q53 q54)
                                                    have q56 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1071883510787653949107876547, 0, 4837349999999999999⟩) (⟨0, 416665, 96746⟩) (⟨357294496651467983035958849, 0, 1612449999999999999⟩) rfl
                                                    have q57 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨357294496651467983035958849, 0, 1612449999999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ q36)
                                                    have q58 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨357294496651467983035958849, 0, 1612449999999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ q36))
                                                      (Cash.Proof.leaf ⟨0, 15464010043633790813, 48373499999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q59 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q56 q57) q58
                                                    have q60 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q30 q31 q34) q55 q59
                                                    let q62 := Cash.Proof.pre (Wing.p w) 1 Cash.Proof.eps
                                                    let q63 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 9999⟩ q62)) 1 Cash.Proof.eps
                                                    let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                                                    let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                                                    let q66 := Cash.Proof.pre (Cash.L.Lg q65) 1 Cash.Proof.eps
                                                    let q67 := Cash.Proof.node (Cash.Proof.node q64 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node
                                                      (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                    have q68 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨625, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q69 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q70 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                    have q71 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q72 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                    have q73 := Cash.L.assemble _ _ _ _ _ _ q7 q7 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q71 q72
                                                    have q74 := Cash.L.assemble _ _ _ _ _ _ q73 q73 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q69 q70
                                                    have q75 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (⟨625, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q76 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                    have q77 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q78 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                    have q79 := Cash.L.assemble _ _ _ _ _ _ q6 q6 (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q77 q78
                                                    have q80 := Cash.L.assemble _ _ _ _ _ _ q79 q79 (@Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl) q75 q76
                                                    have q81 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩
                                                      (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q82 := Cash.L.assemble _ _ _ _ _ _ q74 q80 (@Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨625, 0, 0⟩) rfl) q68 q81
                                                    have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q84 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                    have q85 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                    have q86 := Cash.Proof.both _ _ _ _ _ _ _ q84 q85 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q87 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q82 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨10000, 0, 0⟩) rfl) q83 q86
                                                    have q88 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 9999⟩ q62)
                                                    have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@Cash.Proof.epsR ℝ q5 q62) rfl
                                                    have q90 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q66) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q91 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
                                                      ⟨1, 0, 0⟩ q66) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                    have q92 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                    have q93 := Cash.Proof.left1 _ _ _ _ _ q92 (@Cash.Proof.azr ℝ q5 q64)
                                                    have q94 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q95 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                    have q96 := Cash.Proof.both _ _ _ _ _ _ _ q94 q95 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q97 := Cash.Proof.both _ _ _ _ _ _ _ q93 q96 (@Cash.Proof.azr ℝ q5 q64)
                                                    have q98 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q65) q87 q88 q89 (Cash.Proof.right1 _ _ _ _ _ q90 q91) q97
                                                    have q99 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q100 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p w)) q99 (@Cash.Proof.azr ℝ q5 q65)
                                                    have q101 := _root_.OAI.NumberTheory.RankCircuits.Sharp.Protocols.price w
                                                    have q102 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q100 (And.left q101)
                                                    have q103 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) q89 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q102))
                                                    have q104 := fun (q61 : Cash.L.D q67 3) => Cash.L.orClash _ _ _ _ q98 q103 q61
                                                    have q105 := @Cash.L.unpackD ℝ q5 q67 Cash.Proof.Kind.eq (Cash.L.refute _ _ q104)
                                                    have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 773975⟩) (⟨83333, 0, 773975⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                                    have q107 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨83333, 0, 773975⟩) (⟨83333, 0, 193493⟩) q15 rfl
                                                    have q108 := Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 773975⟩) (⟨0, 83333, 773975⟩) (@Cash.Proof.epsR ℝ q5 q66) rfl
                                                    have q110 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨83333, 0, 773975⟩) (⟨83333, 0, 193493⟩) q17 rfl
                                                    have q111 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q112 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 773975⟩ q63) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 773975⟩ q66) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                      ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                    have q113 := Cash.Proof.heqMul _ _ _ q105 (Cash.Proof.mulL _ _ _ _ _ _ q108 q111 q112)
                                                    have q114 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                                    have q115 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                    have q116 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q117 := Cash.L.log2Lower _ _ q7 (Cash.Proof.left0 _ _ _ _ _ q115 q116)
                                                    have q118 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q119 := Cash.Proof.both _ _ _ _ _ _ _ q115 q118 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q120 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q15 rfl
                                                    have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q123 := Cash.L.posScaleD _ _ _ 2 q114 q122 (Cash.L.negD _ _ 1 q119 (Cash.L.packD _ _ q117))
                                                    have q124 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                    have q125 := Cash.Proof.both _ _ _ _ _ _ _ q35 q124 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q126 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q125 q123)
                                                    have q127 := @Cash.Proof.hpos ℝ q5 (⟨357294496651467983035958849, 0, 1612449999999999999⟩) rfl
                                                    have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨357294496651467983035958849, 0, 1612449999999999999⟩) (⟨0, 357294496651467983035958849, 1612449999999999999⟩)
                                                      (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q129 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨357294496651467983035958849, 0, 1612449999999999999⟩) (⟨30928019932344064333, 0, 96746999999⟩) q15 rfl
                                                    have q130 := Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q131 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 193493⟩) (⟨30928019932344064333, 0, 96746999999⟩)
                                                      (⟨30928019974010564333, 0, 96746999999⟩) rfl
                                                    have q132 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 773975⟩ q63) (Cash.Proof.leaf ⟨30928019974010564333, 0, 96746999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q133 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 357294496651467983035958849, 1612449999999999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 773975⟩ q63)
                                                      (Cash.Proof.leaf ⟨30928019974010564333, 0, 96746999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                    have q134 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q131 q132) q133
                                                    have q135 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 357294496651467983035958849, 1612449999999999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                                                      ⟨83333, 0, 773975⟩ q63) (Cash.Proof.leaf ⟨30928019974010564333, 0, 96746999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                      (Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 773975⟩ q66) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                    have q136 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q113 (Cash.Proof.hmul _ _ _ _ _ q126 q127 q130) (Cash.Proof.left0 _ _ _ _ _ q134 q135)
                                                    have q137 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨357294496651467983035958849, 0, 1612449999999999999⟩) (⟨0, 357294496651467983035958849, 1612449999999999999⟩) rfl
                                                    have q138 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ q36)
                                                    have q139 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 15464010043633790813, 48373499999⟩)
                                                      (⟨30928019974010564333, 0, 96746999999⟩) (⟨0, 16179573899, 13820999999⟩) rfl
                                                    have q140 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 773975⟩ q63) (Cash.Proof.leaf ⟨0, 16179573899, 13820999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q141 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ q36) (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 773975⟩ q63) (Cash.Proof.leaf ⟨0, 16179573899, 13820999999⟩
                                                      (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                    have q142 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q137 q138) (Cash.Proof.right1 _ _ _ _ _ q139 q140) q141
                                                    have q143 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 193493⟩ q36) (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 773975⟩ q63) (Cash.Proof.leaf
                                                      ⟨0, 16179573899, 13820999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 773975⟩ q66)
                                                      (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                    have q144 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q60 q136 (Cash.Proof.right0 _ _ _ _ _ q142 q143)
                                                    let q146 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                                    have q147 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) q89 (Cash.L.packD _ _ q102)
                                                    have q148 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q149 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 10000) q148
                                                    have q150 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p w)) q149 q89
                                                    have q151 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (Wing.p w) 10000) q150
                                                    have q152 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) rfl
                                                    have q153 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (Cash.Proof.normNeg _ _ _ q151 q152) (@Cash.Proof.aj ℝ _ _ _)
                                                    have q155 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨0, 1, 9999⟩) (⟨1, 0, 9999⟩) rfl
                                                    have q156 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q157 := Cash.Proof.both _ _ _ _ _ _ _ q156 q155 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q158 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))
                                                    have q159 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 9999⟩ q62)
                                                    have q160 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q161 := @Cash.Proof.cLeaf ℝ q5 q146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q162 := Cash.Proof.left1 _ _ _ _ _ q161 (@Cash.Proof.azr ℝ q5 q64)
                                                    have q163 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                                    have q166 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q167 := Cash.Proof.both _ _ _ _ _ _ _ q166 q161 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q169 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 773975⟩) (⟨0, 83333, 773975⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                                    have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 773975⟩) (⟨83333, 0, 773975⟩) (@Cash.Proof.epsR ℝ q5 q146) rfl
                                                    have q171 := Cash.Proof.mulL _ _ _ _ _ _ q169 q170 (@Cash.Proof.aj ℝ _ _ _)
                                                    let q174 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q66)
                                                    have q175 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                                    have q176 := Cash.Proof.left0 _ _ _ _ _ q175 (@Cash.Proof.azl ℝ q5 q65)
                                                    have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q178 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                    have q179 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 2⟩) rfl) q177 q178
                                                    have q180 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                    have q181 := Cash.Proof.both _ _ _ _ _ _ _ q35 q180 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q182 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                    have q183 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q184 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 3) q183
                                                    have q185 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q184 q177
                                                    have q186 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q187 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p w)) q186
                                                    have q188 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q62)
                                                    have q189 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 3) q185) q187 q188
                                                    have q190 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q189 price
                                                    have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q5 q62) rfl
                                                    have q193 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 3, 0⟩ q62)
                                                    have q194 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q191 q192 q193) (Cash.L.packD _ _ q190)
                                                    have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                    have q196 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q62) rfl
                                                    have q197 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 2⟩ Cash.Proof.eps) q65
                                                    have q198 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q195 q196 q197) (Cash.L.negD _ _ _ q181 q194)
                                                    have q199 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                                    have q200 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q201 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q199 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 2⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q191 q200
                                                    have q202 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q203 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q66)
                                                    have q205 := fun (q173 : Cash.L.D q174 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q65) q201 q176 (Cash.Proof.left0 _ _ _ _ _ q202 q203) _ _ _ _
                                                      (@Cash.L.topD ℝ q5 q65) q179 q198 q173 (@Eq.refl Bool true)
                                                    have q206 := @Cash.L.unpackD ℝ q5 q174 Cash.Proof.Kind.eq (Cash.L.refute _ _ q205)
                                                    have q207 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                    have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 773975⟩) (⟨83333, 0, 773975⟩) q207 rfl
                                                    have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 773975⟩) (⟨83333, 0, 773975⟩) (@Cash.Proof.epsR ℝ q5 q66) rfl
                                                    have q210 := Cash.Proof.mulL _ _ _ _ _ _ q208 q209 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q212 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                    have q213 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q212 rfl
                                                    have q214 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) q10 rfl
                                                    have q215 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
                                                    have q216 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q217 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q199 q7 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q213 q214 (Cash.Proof.left1 _ _ _ _ _ q215 q216)
                                                      (@Eq.refl Bool true)
                                                    have q218 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 198120⟩) (⟨1, 0, 0⟩) q15 rfl
                                                    have q219 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198120⟩) (⟨0, 125000, 198120⟩) q207 rfl
                                                    have q220 := Cash.Proof.mulL _ _ _ _ _ _ q218 q219 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q221 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 198120⟩) rfl) q220 (Cash.L.packD _ _ q217)
                                                    have q222 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                      ⟨0, 125000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q221
                                                    have q223 := @Cash.Proof.hpos ℝ q5 (⟨2358573899, 0, 13820999999⟩) rfl
                                                    have q224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2358573899, 0, 13820999999⟩) (⟨2358573899, 0, 13820999999⟩) q15 rfl
                                                    have q225 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 198120⟩) (⟨2358573899, 0, 13820999999⟩) (⟨0, 83333, 773975⟩) q207 rfl
                                                    have q226 := Cash.Proof.mulL _ _ _ _ _ _ q224 q225 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q227 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                    have q228 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 4) q227
                                                    have q229 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q5 q36) rfl
                                                    have q230 := Cash.Proof.normMul _ _ _ _ _ q228 (@Cash.Proof.normAtom ℝ q5 t) q229
                                                    have q231 := @Cash.Proof.cLeaf ℝ q5 q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q232 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q231
                                                    have q233 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 4, 0⟩ q36) (Cash.Proof.leaf ⟨0, 1, 0⟩ q146)
                                                    have q234 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q230 q232 q233) (And.right (Cash.L.Rules.exp (-4 * t)))
                                                    have q235 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                    have q236 := Cash.Proof.both _ _ _ _ _ _ _ q235 q161 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q237 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
                                                    have q238 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q146) rfl
                                                    have q239 := Cash.Proof.mulL _ _ _ _ _ _ q237 q238 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q240 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q239 (Cash.L.negD _ _ 4 q236 (Cash.L.packD _ _ q234))
                                                    have q241 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (Cash.Proof.leaf ⟨1, 0, 3⟩ q146)) Cash.Proof.Kind.eq q240
                                                    have q242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 193493⟩) (⟨0, 83333, 193493⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
                                                    have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨0, 83333, 193493⟩) (⟨0, 83333, 773975⟩) (@Cash.Proof.epsR ℝ q5 q146) rfl
                                                    have q244 := Cash.Proof.mulL _ _ _ _ _ _ q242 q243 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q245 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q222 q223 q226) (Cash.Proof.heqMul _ _ _ q241 q244) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                      (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                    have q246 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 83333, 773975⟩ q63) (Cash.Proof.leaf ⟨2358573899, 0, 13820999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q247 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 83333, 193493⟩ q36) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 773975⟩ q63) (Cash.Proof.leaf ⟨2358573899, 0, 13820999999⟩
                                                      (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                    have q248 := @Cash.Proof.cLeaf ℝ q5 q146 (⟨83333, 0, 773975⟩) (⟨0, 83333, 773975⟩) rfl
                                                    have q249 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 773975⟩) (⟨0, 83333, 773975⟩) rfl
                                                    have q250 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 773975⟩ q66)
                                                    have q251 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 773975⟩ q66)
                                                    have q252 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q249 q250) q248 q251
                                                    have q253 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 193493⟩ q36) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 773975⟩ q63) (Cash.Proof.leaf
                                                      ⟨2358573899, 0, 13820999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨83333, 0, 773975⟩ q66)
                                                    have q254 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q246 q247) q252 q253
                                                    have q256 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨83333, 0, 193493⟩) (⟨0, 83333, 193493⟩) rfl
                                                    have q257 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨83333, 0, 773975⟩) (⟨0, 83333, 773975⟩) rfl
                                                    have q258 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 16179573899, 13820999999⟩) (⟨2358573899, 0, 13820999999⟩)
                                                      (⟨0, 1, 0⟩) rfl
                                                    have q259 := Cash.Proof.both _ _ _ _ _ _ _ q257 q258 (@Cash.Proof.azl ℝ _ _)
                                                    have q260 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q261 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨0, 83333, 773975⟩) (⟨83333, 0, 773975⟩) rfl
                                                    have q262 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q263 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193493⟩
                                                      (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q264 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q256 q259 q260) (Cash.Proof.left0 _ _ _ _ _ q261 q262) q263
                                                    have q267 := fun (q1 : ¬q3 ≤ Wing.p w / 10000) => have q154 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q153 (Cash.Proof.negLE _ _ _ q1) :); have q165 := (fun (q145 : Cash.L.D
                                                      (Cash.Proof.node q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q146)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q88 q158 (Cash.Proof.left0 _ _ _ _ _ q160 q159) q162 _ _ 2 _ q147 q163
                                                      (Cash.L.negD _ _ 1 q157 (Cash.L.packD _ _ q154)) q145 (@Eq.refl Bool true) :); have q168 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (Cash.Proof.leaf
                                                      ⟨1, 0, 0⟩ q146)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q167 (Cash.L.refute _ _ q165)) :); have q172 := (Cash.Proof.hmul _ _ _ _ _ q168 (@Cash.Proof.hpos ℝ q5
                                                      (⟨83333, 0, 773975⟩) rfl) q171 :); have q211 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q172 (Cash.Proof.heqMul _ _ _ q206 q210) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                      (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q255 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q211 q245 q254 :);
                                                      have q265 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q144 q255 q264 :); have q266 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q265
                                                      (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q118 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q266 :)
                                                    exact Classical.byContradiction q267)⟩,
    ⟨ht,congrArg Band.a h,congrArg Band.b h,rfl⟩,e,l⟩

namespace Shape
variable {k : Kite} {t : ℝ} (s : Shape k t)
include s

theorem scale : k.base.L * k.base.a = exp t := by
  rw [←s.left,Wing.high_a,k.left]

theorem ends {u} (h : u ∈ Set.Icc (0:ℝ) 1) :
    |(k.wing u).high.a - exp t| ≤ exp (-2*t) ∧
    |(k.wing u).high.b - 1.5*exp t| ≤ exp (-2*t) := by
  have d : k.base.L * k.drift u ≤ exp (-2*t) := by
    rw [k.drift_eq ⟨h.1,h.2.trans (by norm_num)⟩,←mul_assoc,s.scale,s.width]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q3 := rexp (-4 * t)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps)
     let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
     have q9 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q10 := Cash.Proof.left0 _ _ _ _ _ q9 (@Cash.Proof.azl ℝ q6 q7)
     have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (And.left (Cash.L.Rules.exp (-4 * t)))
     let q14 := Cash.Proof.pre q3 1 (Cash.Proof.pre u 1 Cash.Proof.eps)
     let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q17 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp t) 1 Cash.Proof.eps))
     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp t)) q16 q17
     have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (And.left (Cash.L.Rules.exp t))
     let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp t) 1 q14)
     have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q16 (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-2 * t)))
     have q23 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre u 1 Cash.Proof.eps)
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q23) rfl
     have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 u) q24
     have q26 := Cash.Proof.preL (rexp t) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q14)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
     have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp t)) q25 q27
     have q29 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (rexp (-2 * t)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp (-2 * t))) q29
     have q31 := @Cash.Proof.aj ℝ q6 q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-2 * t)) 1 Cash.Proof.eps))
     have q33 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp (-2 * t))) (@Cash.Proof.normAtom ℝ q6 (log (rexp (-2 * t))))
     have q34 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (rexp (-2 * t)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q35 := Cash.Proof.left1 _ _ _ _ _ q34 (@Cash.Proof.azr ℝ q6 q21)
     let q36 := Cash.Proof.pre (log (rexp (-2 * t))) 1 Cash.Proof.eps
     have q37 := @Cash.Proof.cLeaf ℝ q6 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q38 := Cash.Proof.pre (Cash.L.Lg q21) 1 Cash.Proof.eps
     have q39 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
     have q40 := @Cash.Proof.cLeaf ℝ q6 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q41 := @Cash.Proof.cLeaf ℝ q6 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
     let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
     have q45 := Cash.L.negD _ _ _ q42 (@Cash.L.topD ℝ q6 (Cash.Proof.node q43 q44))
     have q52 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q53 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q55 := Cash.Proof.both _ _ _ _ _ _ _ q53 q54 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q56 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 u) q56
     have q58 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
     have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q57 q58
     have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 (And.right h)
     have q63 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     have q66 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
     have q67 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q68 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q69 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have q70 := Cash.L.log2Upper _ _ q67 (Cash.Proof.left1 _ _ _ _ _ q68 q69)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q72 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q72 rfl
     have q74 := Cash.Proof.mulL _ _ _ _ _ _ q71 q73 (@Cash.Proof.aj ℝ _ _ _)
     have q75 := Cash.L.posScaleD _ _ _ 1 q66 q74 (Cash.L.packD _ _ q70)
     have q76 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q75
     have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨693147190, 0, 0⟩) (⟨693147190, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨693147190, 0, 0⟩) (⟨0, 1000000000, 0⟩) q72 rfl
     have q79 := Cash.Proof.mulL _ _ _ _ _ _ q77 q78 (@Cash.Proof.aj ℝ _ _ _)
     have q80 := Cash.Proof.hmul _ _ _ _ _ q76 (@Cash.Proof.hpos ℝ q6 (⟨693147190, 0, 0⟩) rfl) q79
     have q81 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 2) q81
     let q83 := Cash.Proof.pre t 1 Cash.Proof.eps
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q6 q83) rfl
     have q85 := Cash.Proof.normMul _ _ _ _ _ q82 (@Cash.Proof.normAtom ℝ q6 t) q84
     have q86 := Cash.Proof.normSub _ _ _ _ _ q85 (@Cash.Proof.normNeg ℝ _ _ q43 _ (@Cash.Proof.normAtom ℝ q6 (log (rexp (-2 * t)))) q40) (@Cash.Proof.ajs ℝ _ _ _)
     have q87 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q86 (And.right (Cash.L.Rules.exp (-2 * t)))
     have q88 := @Cash.Proof.cLeaf ℝ q6 q83 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q89 := Cash.Proof.both _ _ _ _ _ _ _ q37 q88 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q90 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q43 (Cash.Proof.leaf ⟨2, 0, 0⟩ q83)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q89 (Cash.L.packD _ _ q87))
     let q92 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps)
     let q93 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
     let q94 := Cash.Proof.node q92 (Cash.Proof.node q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q93))
     have q95 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 (log q3))
     have q96 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q93) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
     have q97 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q98 := @Cash.Proof.cLeaf ℝ q6 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q99 := Cash.Proof.both _ _ _ _ _ _ _ q97 q98 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q100 := Cash.Proof.left1 _ _ _ _ _ q99 (@Cash.Proof.azr ℝ q6 q92)
     have q101 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q95 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q15) q24 q96 q100
     have q105 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps)
     have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q105 (@Eq.refl Bool true)
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) rfl
     have q108 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q93) rfl
     have q109 := Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj ℝ _ _ _)
     have q110 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q93))
     have q113 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨693147190, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q43 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps)))
     have q114 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q93)
     have q115 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q93) (Cash.Proof.leaf ⟨0, 1000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have q116 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q93) (Cash.Proof.leaf ⟨0, 1000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨2, 0, 0⟩ q83)
     have q117 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q114 q115) q116
     have q118 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨693147190, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q43 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node
       (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q93) (Cash.Proof.leaf ⟨0, 1000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.leaf
       ⟨2, 0, 0⟩ q83))
     have q124 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q125 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 4) q124
     have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q6 q83) rfl
     have q127 := Cash.Proof.normMul _ _ _ _ _ q125 (@Cash.Proof.normAtom ℝ q6 t) q126
     have q128 := @Cash.Proof.cLeaf ℝ q6 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q129 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3)) q128
     have q130 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 4, 0⟩ q83) (Cash.Proof.leaf ⟨0, 1, 0⟩ q93)
     have q131 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q127 q129 q130) (And.right (Cash.L.Rules.exp (-4 * t)))
     have q132 := @Cash.Proof.cLeaf ℝ q6 q83 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q133 := Cash.Proof.both _ _ _ _ _ _ _ q98 q132 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q134 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q93) (Cash.Proof.leaf ⟨4, 0, 0⟩ q83)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q133 (Cash.L.packD _ _ q131))
     have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q93) rfl
     have q136 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q6 q83) rfl
     have q137 := Cash.Proof.mulL _ _ _ _ _ _ q135 q136 (@Cash.Proof.aj ℝ _ _ _)
     have q138 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
     have q139 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q140 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q141 := Cash.L.log2Lower _ _ q67 (Cash.Proof.left0 _ _ _ _ _ q139 q140)
     have q142 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q143 := Cash.Proof.both _ _ _ _ _ _ _ q139 q142 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q144 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q72 rfl
     have q146 := Cash.Proof.mulL _ _ _ _ _ _ q144 q145 (@Cash.Proof.aj ℝ _ _ _)
     have q147 := Cash.L.posScaleD _ _ _ 2 q138 q146 (Cash.L.negD _ _ 1 q143 (Cash.L.packD _ _ q141))
     have q148 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q149 := Cash.Proof.both _ _ _ _ _ _ _ q53 q148 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q150 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q149 q147)
     have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨693147180, 0, 0⟩) (⟨0, 693147180, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q152 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨693147180, 0, 0⟩) (⟨1000000000, 0, 0⟩) q72 rfl
     have q153 := Cash.Proof.mulL _ _ _ _ _ _ q151 q152 (@Cash.Proof.aj ℝ _ _ _)
     have q154 := Cash.Proof.hmul _ _ _ _ _ q150 (@Cash.Proof.hpos ℝ q6 (⟨693147180, 0, 0⟩) rfl) q153
     have q155 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q134 q137) q154 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q157 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log (rexp t)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q158 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (rexp t))) q157
     have q159 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp t)) 1 Cash.Proof.eps))
     have q160 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) q158 q159
     have q161 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q160 (And.right (Cash.L.Rules.exp t))
     have q162 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log (rexp t)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q163 := @Cash.Proof.cLeaf ℝ q6 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q164 := Cash.Proof.both _ _ _ _ _ _ _ q162 q163 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q165 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp t)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q83)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q164 (Cash.L.packD _ _ q161))
     have q166 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (log (rexp t)) 1 Cash.Proof.eps)
     have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q166 rfl
     have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q83) rfl
     have q169 := Cash.Proof.mulL _ _ _ _ _ _ q167 q168 (@Cash.Proof.aj ℝ _ _ _)
     have q170 := @Cash.Proof.cLeaf ℝ q6 q83 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
     have q171 := Cash.Proof.both _ _ _ _ _ _ _ q53 q170 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q172 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
     have q173 := Cash.Proof.both _ _ _ _ _ _ _ q172 q163 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q174 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
     have q175 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 10) q174
     have q176 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
     have q177 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) q175 q176
     have q178 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q177 (large s)
     have q179 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q180 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q6 q83) rfl
     have q181 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q83)
     have q182 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q179 q180 q181) (Cash.L.negD _ _ 5 q173 (Cash.L.packD _ _ q178))
     have q183 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q83)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q171 q182)
     have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q83) rfl
     have q186 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q83)
     have q187 := Cash.Proof.hmul _ _ _ _ _ q183 (@Cash.Proof.hpos ℝ q6 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q184 q185 q186)
     let q189 := Cash.Proof.node q92 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp t)) 1 Cash.Proof.eps)) q44)
     have q191 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp t)) (@Cash.Proof.normAtom ℝ q6 (log (rexp t)))
     have q192 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp t)) 1 Cash.Proof.eps)) q92
     have q193 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q194 := Cash.Proof.both _ _ _ _ _ _ _ q193 (Cash.Proof.left0 _ _ _ _ _ q162 q39) q39
     have q195 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q191 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q15) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q21) q27 q192 q194
     have q196 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q197 := Cash.Proof.both _ _ _ _ _ _ _ q157 q41 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q198 := Cash.Proof.both _ _ _ _ _ _ _ q196 q197 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q203 := @Cash.Proof.aLeaf ℝ q6 q83 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q204 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q83) q44
     have q205 := @Cash.Proof.azl ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q83) q44)
     have q206 := Cash.Proof.both _ _ _ _ _ _ _ q162 (Cash.Proof.right0 _ _ _ _ _ q203 q204) q205
     have q207 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q92) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q83) q44)
     have q209 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨0, 693147180, 0⟩) (⟨0, 10, 0⟩) (⟨0, 693147190, 0⟩) rfl
     have q210 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q92
     have q211 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 693147190, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q92)
     have q212 := @Cash.Proof.aLeaf ℝ q6 q83 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q213 := @Cash.Proof.cLeaf ℝ q6 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q214 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ q83)
     have q215 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q93) (Cash.Proof.leaf ⟨1000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf
       ⟨0, 2, 0⟩ q83)
     have q216 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q212 q213 q214) q215
     have q217 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 693147190, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q92)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q93)
       (Cash.Proof.leaf ⟨1000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2, 0⟩ q83))
     have q218 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q209 q210 q211) q216 q217
     have q220 := @Cash.Proof.cLeaf ℝ q6 q83 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q221 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1000000000, 0⟩) (⟨1000000000, 0, 0⟩) rfl
     have q222 := Cash.Proof.both _ _ _ _ _ _ _ q128 q221 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q223 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
     have q224 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q222 q223) q220 q223
     have q225 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨693147190, 0, 0⟩) (⟨0, 693147190, 0⟩) rfl
     have q226 := Cash.Proof.both _ _ _ _ _ _ _ q225 (@Cash.Proof.both ℝ _ q43 _ _ q92 _ _ _ q40 q193 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q227 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
     have q230 := fun (q1 : ¬rexp t * (q3 * u) ≤ rexp (-2 * t)) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q28 q30 q31) (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q47 := (fun
       (q20 : Cash.L.D q21 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q21) q33 q35 (Cash.Proof.left0 _ _ _ _ _ q37 q39) _ 1 1 7 q20 (Cash.L.packD _ _ q22) (Cash.L.packD _ _ q32) q45
       (@Eq.refl Bool true) :); have q49 := (fun (q13 : Cash.L.D q15 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q14 _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ q14 q14 1 (@Cash.Proof.epsL ℝ _ q14)) rfl) 1 _ _
       (Cash.L.packD _ _ q19) q13 (Cash.L.refute _ _ q47) rfl :); have q51 := (fun (q11 : Cash.L.D q7 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ q3 _ _ _ 1
       (@Cash.Proof.epsL ℝ _ _)) rfl) 1 _ _ (Cash.L.packD _ _ q12) q11 (Cash.L.refute _ _ q49) rfl :); have q62 := (fun (q5 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q10 (@Cash.Proof.azr ℝ _ _) _ _ 6 _ (Cash.L.refute _ _ q51) q52 (Cash.L.negD _ _ 5 q55 (Cash.L.packD _ _ q60)) q5 rfl :);
       have q65 := (@Cash.L.unpackD ℝ q6 q64 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q63 (Cash.L.refute _ _ q62)) :); have q102 := (@Cash.L.weaken ℝ _ q15 1 3 rfl (Cash.L.refute _ _ q49) :); have q103 := (fun (q91 : Cash.L.D q94 3) =>
       Cash.L.orClash _ _ _ _ q101 q102 q91 :); have q104 := (@Cash.L.unpackD ℝ q6 q94 Cash.Proof.Kind.eq (Cash.L.refute _ _ q103) :); have q111 := (Cash.Proof.heqMul _ _ _ q104 (Cash.Proof.mulL _ _ _ _ _ _ q106 q109 q110) :);
       have q112 := (Cash.Proof.hadd _ _ _ _ _ q90 q111 (@Cash.Proof.both ℝ _ q43 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q43 _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q119 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q80 q112 (Cash.Proof.both _ _ _ _ _ _ _ q113 q117 q118) :); have q122 := (fun (q120 : Cash.L.D (Cash.Proof.node q43 q44) 5) =>
       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q21) q33 q35 (Cash.Proof.left0 _ _ _ _ _ q37 q39) _ 1 1 6 (@Cash.L.topD ℝ q6 q21) (Cash.L.packD _ _ q22) (Cash.L.packD _ _ q32)
       (@Cash.L.negD ℝ _ _ _ 5 q42 q120) rfl :); have q123 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q42 (Cash.L.refute _ _ q122)) :);
       have q156 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q123 q155 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _)) :); have q190 := (@Cash.L.weaken ℝ _ q21 1 3 rfl (Cash.L.refute _ _ q47) :); have q200 := (fun (q188 : Cash.L.D q189 3) => Cash.L.orClash _ _ _ _ q195 q190 (Cash.L.negD _ _ _ q198 q188) :);
       have q201 := (@Cash.L.unpackD ℝ q6 q189 Cash.Proof.Kind.eq (Cash.L.refute _ _ q200) :); have q202 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q187 q201 (@Cash.Proof.both ℝ _ _ _ q92 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q92)
       (@Cash.Proof.right1 ℝ _ _ q44 _ _ _ (@Cash.Proof.aj ℝ _ _ q44) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q208 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q165 q169) q202
       (Cash.Proof.right1 _ _ _ _ _ q206 q207) :); have q219 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q156 q208 q218 :); have q228 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q119 q219
       (Cash.Proof.both _ _ _ _ _ _ _ q226 q224 q227) :); have q229 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q65 q228 q97 :); (Cash.Proof.hfalse q229 :)
     exact Classical.byContradiction q230)
  constructor
  · rw [←s.left,Wing.high_a,Wing.high_a,Kite.L,(k.endpoints _).1]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast k.base.L
     let q3 := q2 * (k.base.b.a - Kite.drift k u) - q2 * k.base.b.a
     let q4 := |q3|
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q8 := |q3|
     have q9 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps)
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q9) rfl
     have q11 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre k.base.b.a 1 Cash.Proof.eps)
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q11) rfl
     have q13 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre k.base.b.a 1 Cash.Proof.eps)))
     have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
       (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q10 q12 q13)
     have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 k.base.b.a) q12
     have q16 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q2 1 (Cash.Proof.pre k.base.b.a 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps)))
     have q18 := Cash.Proof.normSub _ _ _ _ _ q14 (Cash.Proof.normNeg _ _ _ q15 q16) (Cash.Proof.left1 _ _ _ _ _ q16 q17)
     have q19 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q19
     have q21 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
     have q23 := fun (q6 : q8 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q18 q20 q21) q6
     have q25 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q26 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
     have q27 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q18 q25) q20 q26
     have q29 := fun (q24 : q8 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q27 q24
     have q30 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q3))
     have q32 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (rexp (-2 * t)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-2 * t))) q32
     have q34 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-2 * t)) 1 Cash.Proof.eps))
     have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q33 q34
     have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (@Cash.Rules.natNonneg ℝ q7 k.base.L)
     have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (@And.left _ _ (@Kite.slow k u))
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q9) rfl
     have q40 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps))
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q40 (@Eq.refl Bool true)
     have q42 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q37 q38 q39) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q41
     have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 (Kite.drift k u)) q39
     have q44 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q45 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-2 * t)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps)))
     have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-2 * t))) (Cash.Proof.normNeg _ _ _ q43 q44) q45
     have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 d
     have q48 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q49 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-2 * t)) 1 Cash.Proof.eps))
     have q50 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q42 q47 (Cash.Proof.right0 _ _ _ _ _ q48 q49)
     have q57 := fun (q1 : ¬q4 ≤ rexp (-2 * t)) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (Cash.Proof.negLE _ _ _ q1) :); have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q36 q50 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
       (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q53 := (fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf
       ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps))))) => have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q51
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q25 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q52 :) :); have q54 := (Or.resolve_left (Or.imp q23 q29 (And.right q30)) q53 :);
       have q55 := (Cash.Proof.hadd _ _ _ _ _ q36 q47 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q17) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q56 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q54 q55 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q44 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q56 :)
     exact Classical.byContradiction q57)
  · rw [←s.right,Wing.high_b,Wing.high_b,Kite.L,(k.endpoints _).2]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast k.base.L
     let q3 := q2 * (k.base.b.b + Kite.drift k u) - q2 * k.base.b.b
     let q4 := |q3|
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q8 := |q3|
     have q9 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps)
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q9) rfl
     have q11 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps)
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q11) rfl
     have q13 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps)))
     have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q10 q12 q13)
     have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 k.base.b.b) q12
     have q16 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q2 1 (Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps)))
     have q18 := Cash.Proof.normSub _ _ _ _ _ q14 (Cash.Proof.normNeg _ _ _ q15 q16) (Cash.Proof.left1 _ _ _ _ _ q16 q17)
     have q19 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q19
     have q21 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
     have q23 := fun (q6 : q8 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q18 q20 q21) q6
     have q25 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
     have q27 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q18 q25) q20 q26
     have q29 := fun (q24 : q8 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q27 q24
     have q30 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q3))
     have q32 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (rexp (-2 * t)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-2 * t))) q32
     have q34 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-2 * t)) 1 Cash.Proof.eps))
     have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q33 q34
     have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-2 * t))) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normMul ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ _ _) q10) q25)
       (@Cash.Proof.ajs ℝ _ _ _)
     have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 d
     have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (@Cash.Rules.natNonneg ℝ q7 k.base.L)
     have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (@And.left _ _ (@Kite.slow k u))
     have q45 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps))
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q45 (@Eq.refl Bool true)
     have q47 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q43 q44 q10) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q46
     have q48 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q49 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-2 * t)) 1 Cash.Proof.eps))
     have q50 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q47 q38 (Cash.Proof.right0 _ _ _ _ _ q48 q49)
     have q53 := fun (q1 : ¬q4 ≤ rexp (-2 * t)) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (Cash.Proof.negLE _ _ _ q1) :); have q39 := (Cash.Proof.hadd _ _ _ _ _ q36 q38 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
       (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q41 := (fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
       (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Kite.drift k u) 1 Cash.Proof.eps))))) => have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q39
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q25 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q40 :) :); have q42 := (Or.resolve_left (Or.imp q23 q29 (And.right q30)) q41 :);
       have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q36 q50 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q17) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q51 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :);
       (Cash.Proof.hfalse q52 :)
     exact Classical.byContradiction q53)

theorem excess {u C} (x : Batch P K) (h : (k.wing u).cost x ≤ C*t) :
    x.excess (k.wing u).high k.base.m ≤ C*k.base.L^2*exp (-t)*t := by
  rw [Wing.cost_eq,k.m,k.L,k.a] at h
  have a : 0 < k.base.a / k.base.L := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : ℝ := Nat.cast k.base.L
                                          let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          have q5 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                          have q6 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q6
                                          have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k.base.m)) q7 (@Cash.Proof.ajs ℝ _ _ _)
                                          have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (And.left (mL k.base))
                                          have q10 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                          have q13 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q14 := Cash.Proof.both _ _ _ _ _ _ _ q6 q13 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                          have q15 := Cash.L.negD _ _ 6 q14 (Cash.L.negD _ _ 5 q12 (Cash.L.packD _ _ q9))
                                          have q17 := fun (q3 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast k.base.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                            Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                            (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q3 q5 q15 (@Cash.L.topD ℝ _ _) rfl
                                          have q19 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q2))
                                          let q21 := q2⁻¹
                                          let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q21 1 Cash.Proof.eps)
                                          have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                            (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (span k.base))
                                          have q26 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q21 1 Cash.Proof.eps)
                                          have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.base.a _ _ _ 1 q26) rfl
                                          have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 k.base.a) (@Cash.Proof.normAtom ℝ q4 q21) q27
                                          have q29 := Eq.trans (@Cash.Rules.div_rule ℝ q4 k.base.a q2) q28
                                          have q30 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre k.base.a 1 (Cash.Proof.pre q21 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q29 q30) (@Cash.Proof.azl ℝ _ _)
                                          have q33 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre k.base.a 1 (Cash.Proof.pre q21 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                          have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q21) q38 (@Cash.Proof.azr ℝ q4 q24)
                                          have q44 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q44
                                          have q46 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                          have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q45 q46
                                          have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q38 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q4 k.base.L)
                                          have q51 := fun (q43 : q2 < 0) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q47 q43 :); have q50 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q48) (Cash.L.negD _ _ 5 q44
                                            (Cash.L.packD _ _ q49)) :); (Cash.L.botD _ q50 :)
                                          have q53 := fun (q36 : Cash.L.D q24 2) => have q42 := (fun (q37 : 0 ≤ q21) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 q37 :); have q41 := (Cash.L.intersect _ 5 _
                                            (Cash.L.packD _ _ q40) q36 :); (Cash.L.botD _ q41 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q4 q2)) q42 q51 :)
                                          have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q4
                                            (Nat.cast k.base.m)) q11) (@Cash.Proof.ajs ℝ _ _ _)) (Lm k.base)
                                          have q64 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q13 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q63)
                                          have q65 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))
                                          have q66 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (log q2))
                                          have q67 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q68 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))
                                          have q69 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q70 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                          have q71 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                            (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)))
                                          have q73 := fun (q1 : ¬0 < k.base.a / q2) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 (Cash.Proof.negLT _ _ _ q1) :); have q35 := (fun (q23 : Cash.L.D q24 1) =>
                                            Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 1 _ 6 (Cash.L.packD _ _ q25) q23 (Cash.L.negD _ _ 5 q33
                                            (Cash.L.packD _ _ q32)) rfl :); have q54 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q35) (Cash.L.refute _ _ q53) :); have q56 := (fun (q20 : 0 < q21) =>
                                            have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q21 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q21) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                            (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q20 :); have q55 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q22) (@Cash.L.weaken ℝ _ q24 4 6 rfl q54) :); (Cash.L.botD _ q55 :) :);
                                            have q61 := (fun (q18 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) 1) => have q60 := (fun (q57 : q2 ≤ 0) =>
                                            have q58 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 q57 :); have q59 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q58) (Cash.L.negD _ _ _ q44 q18) :); (Cash.L.botD _ q59 :) :); (Or.elim
                                            (And.left q19) q56 q60 :) :); have q62 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q61) (Cash.L.packD _ _ q49) :);
                                            (Cash.L.OrderBox.conflict _ _ _ _ _ _ q65 q66 (Cash.Proof.left1 _ _ _ _ _ q67 q68) (Cash.Proof.left1 _ _ _ _ _ q69 q70) _ _ 6 _ (Cash.L.refute _ _ q17) q62 q64 q71 (@Eq.refl Bool true) :)
                                          exact Classical.byContradiction q73)
  apply le_of_mul_le_mul_left _ a
  rw [div_mul_eq_mul_div]
  apply h.trans_eq
  conv_rhs => rw [Real.exp_neg,←s.scale]
  have l : 0 < (k.base.L:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   have q4 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                   have q5 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q5
                                   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k.base.m)) q6 (@Cash.Proof.ajs ℝ _ _ _)
                                   have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (And.left (mL k.base))
                                   have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q13 := Cash.Proof.both _ _ _ _ _ _ _ q5 q12 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q14 := Cash.L.negD _ _ 6 q13 (Cash.L.negD _ _ 5 q11 (Cash.L.packD _ _ q8))
                                   have q16 := fun (q2 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast k.base.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                     (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q4 q14 (@Cash.L.topD ℝ _ _) rfl
                                   have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                     (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 k.base.L)
                                   have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k.base.L)) q19
                                   have q21 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps))
                                   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 q21
                                   have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k.base.L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3
                                     (Nat.cast k.base.m)) q10) (@Cash.Proof.ajs ℝ _ _ _)) (Lm k.base)
                                   have q26 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q25)
                                   have q27 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))
                                   have q28 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps))
                                   have q29 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))
                                   have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q31 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                   have q32 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q33 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q35 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                   have q37 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast k.base.L))) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (Cash.Proof.negLT _ _ _ q1) :); have q24 := (Cash.L.intersect _ 5 6
                                     (Cash.L.packD _ _ q17) (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q23)) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q27 q28 (Cash.Proof.left1 _ _ _ _ _ q18 q29) (Cash.Proof.left0 _ _ _ _ _ q30 q31) _ _ 6 7
                                                                                                                  (Cash.L.refute _ _ q16) q24 q26 (Cash.L.negD _ _ _ q34 q35) (@Eq.refl Bool true) :)
                                   exact Classical.byContradiction q37)
  have p : 0 < k.base.a := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                               have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                 (@Cash.Proof.azr ℝ _ _)) (And.left (span k.base))
                               have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.base.a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.base.a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 k.base.a) q5
                               have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre k.base.a 1 Cash.Proof.eps))
                               have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                               have q11 := fun (q1 : ¬0 < k.base.a) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q3)
                                 (Cash.L.negD _ _ 5 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                               exact Classical.byContradiction q11)
  field_simp

theorem lag_bound {D A} (d : 1 ≤ D) (a : 100*(D + rdLog K + 20) ≤ A)
    (l : log k.base.L ≤ t) :
    k.lag K D ≤ A*t := by
  have b : log (3*k.base.L/k.r) ≤ 6*t := by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                             let q3 : ℝ := Nat.cast k.base.L
                                             let q4 := log (3 * q3 / k.r)
                                             have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
                                             let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                             have q7 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                             have q8 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                             have q9 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                             have q10 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q9 rfl
                                             have q11 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                             have q12 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) q11 rfl
                                             have q13 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
                                             have q14 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                             have q15 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q7 q8 (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q10 q12 (Cash.Proof.left0 _ _ _ _ _ q13 q14) (@Eq.refl Bool true)
                                             have q16 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨198121, 0, 0⟩) (⟨0, 198121, 0⟩) rfl
                                             have q17 := Cash.Proof.both _ _ _ _ _ _ _ q13 q16 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q18 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                             have q19 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) q18 rfl
                                             have q20 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                             have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 198121, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 198121, 124999⟩) q20 rfl
                                             have q22 := Cash.Proof.mulL _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj ℝ _ _ _)
                                             have q23 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 124999⟩) rfl) q22 (Cash.L.negD _ _ 1 q17 (Cash.L.packD _ _ q15))
                                             have q24 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q25 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198121, 124999⟩) (⟨198121, 0, 124999⟩) rfl
                                             have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q27 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                               ⟨198121, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q26 q23)
                                             let q28 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                             have q29 := @Cash.Proof.cLeaf ℝ q6 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3)) q29
                                             let q31 := Cash.Proof.pre t 1 Cash.Proof.eps
                                             let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                                             let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                             have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) q30 (@Cash.Proof.ajs ℝ q6 q32 q33)
                                             have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 l
                                             have q36 := @Cash.Proof.cLeaf ℝ q6 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q37 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q39 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q40 := Cash.Proof.both _ _ _ _ _ _ _ q29 q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q41 := Cash.L.negD _ _ 6 q40 (Cash.L.negD _ _ 5 q38 (Cash.L.packD _ _ q35))
                                             have q42 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q33 q32) Cash.Proof.Kind.ge q41
                                             let q44 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                             let q45 := Cash.Proof.leaf ⟨3, 0, 0⟩ q44
                                             let q46 := Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps
                                             let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                                             let q48 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                             let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
                                             let q50 := Cash.Proof.pre (log k.r⁻¹) 1 Cash.Proof.eps
                                             let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                                             let q52 := Cash.Proof.node (Cash.Proof.node q47 q49) q51
                                             have q53 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q44) rfl
                                             have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 3) (@Cash.Proof.normAtom ℝ q6 q3) q53
                                             let q55 := Cash.Proof.pre k.r⁻¹ 1 Cash.Proof.eps
                                             have q56 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q55)
                                             have q57 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q56 rfl
                                             have q58 := Cash.Proof.normMul _ _ _ _ _ q54 (@Cash.Proof.normAtom ℝ q6 (k.r⁻¹)) q57
                                             have q59 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (3 * q3) k.r) q58
                                             have q60 := Cash.L.linkGiven _ _ _ q59 (@Cash.Proof.normAtom ℝ q6 q4)
                                             have q61 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q6 (k.r⁻¹))) (@Cash.Proof.normAtom ℝ q6
                                               (log k.r⁻¹))
                                             have q62 := @Cash.Proof.cLeaf ℝ q6 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q63 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                                             have q65 := Cash.Proof.left0 _ _ _ _ _ q63 (@Cash.Proof.azl ℝ q6 q64)
                                             have q66 := Cash.Proof.both _ _ _ _ _ _ _ q65 q62 (@Cash.Proof.azr ℝ q6 q64)
                                             have q67 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q45) q61 q60 q57 (@Cash.Proof.aj ℝ q6 q47 q51) q66
                                             let q69 := Cash.Proof.pre q3 1 q55
                                             let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
                                             have q72 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨6, 0, 0⟩ q31)
                                             have q73 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                             have q74 := Cash.Proof.left1 _ _ _ _ _ q73 (@Cash.Proof.azr ℝ q6 q64)
                                             have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q31) rfl
                                             have q77 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                             have q78 := Cash.Proof.left0 _ _ _ _ _ q77 (@Cash.Proof.azl ℝ q6 q32)
                                             have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q80 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                                             have q81 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨10, 0, 0⟩) rfl) q79 q80
                                             have q82 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q83 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                             have q84 := Cash.Proof.both _ _ _ _ _ _ _ q82 q83 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q85 := Cash.Proof.both _ _ _ _ _ _ _ q77 q37 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q86 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                             have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 10) q86
                                             have q88 := @Cash.Proof.ajs ℝ q6 q32 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                             have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) q87 q88
                                             have q90 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q89 (large s)
                                             have q91 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q6 q31) rfl
                                             have q93 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q31)
                                             have q94 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q91 q92 q93) (Cash.L.negD _ _ 5 q85 (Cash.L.packD _ _ q90))
                                             have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q31) rfl
                                             have q97 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q32
                                             have q98 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q95 q96 q97) (Cash.L.negD _ _ _ q84 q94)
                                             have q99 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q100 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             let q102 := Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps
                                             have q103 := @Cash.Proof.cLeaf ℝ q6 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q104 := Cash.Proof.both _ _ _ _ _ _ _ q101 q103 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q105 := @Cash.L.topD ℝ q6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q102))
                                             have q106 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                             have q107 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q108 := Cash.L.assemble _ _ _ _ _ _ q8 q106 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl) q107 (@Cash.Proof.ajs ℝ _ _ _)
                                             have q109 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q110 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q111 := Cash.Proof.both _ _ _ _ _ _ _ q109 q110 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q112 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
                                             have q114 := fun (q76 : Cash.L.D q32 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q32) q108 q78
                                               (Cash.Proof.left0 _ _ _ _ _ q111 q112) _ _ _ 7 q76 q81 q98 (Cash.L.negD _ _ _ q104 q105) (@Eq.refl Bool true)
                                             have q115 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨6, 0, 0⟩) rfl) q75 (Cash.L.refute _ _ q114)
                                             have q116 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q31) rfl
                                             have q117 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 6) (@Cash.Proof.normAtom ℝ q6 t) q116
                                             have q118 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                             have q119 := @Cash.Proof.aj ℝ q6 q64 (Cash.Proof.leaf ⟨0, 6, 0⟩ q31)
                                             have q120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (Cash.Proof.normNeg _ _ _ q117 q118) q119
                                             let q122 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨6, 0, 0⟩ q31)) 1 Cash.Proof.eps
                                             have q123 := @Cash.Proof.cLeaf ℝ q6 q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q64) 1 Cash.Proof.eps)
                                             have q125 := Cash.Proof.left1 _ _ _ _ _ q123 (@Cash.Proof.azr ℝ q6 q124)
                                             have q126 := @Cash.L.topD ℝ q6 (Cash.Proof.node q124 (Cash.Proof.leaf ⟨0, 1, 0⟩ q122))
                                             have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                                             have q134 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                               (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q6 k.base.L)
                                             have q136 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 k.r))
                                             let q142 := Cash.Proof.pre k.r 1 Cash.Proof.eps
                                             have q143 := @Cash.Proof.cLeaf ℝ q6 q142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q144 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 k.r) q143
                                             have q145 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q142)
                                             have q146 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q144 q145
                                             have q148 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q149 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q142)
                                             have q150 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 k.r) q148 q149
                                             have q151 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q150 (And.left (spread k))
                                             have q153 := fun (q141 : k.r ≤ 0) => have q147 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q146 q141 :); have q152 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q147) (Cash.L.negD _ _ 1 q143
                                               (Cash.L.packD _ _ q151)) :); (Cash.L.botD _ q152 :)
                                             have q154 := fun (q135 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) 6) => have q140 := (fun (q137 : 0 < k.r⁻¹) => have q138 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                               (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (k.r⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
                                               (@Cash.Proof.azr ℝ _ _)) q137 :); have q139 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q138) q135 :); (Cash.L.botD _ q139 :) :); (Or.elim (And.left q136) q140 q153 :)
                                             have q156 := fun (q132 : Cash.L.D q70 2) => Cash.L.Product.conflict _ _ _ q133 5 _ _ (Cash.L.packD _ _ q134) (Cash.L.refute _ _ q154) q132 (@Eq.refl Bool true)
                                             have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q69) (@Eq.refl Bool true)
                                             have q160 := @Cash.Proof.cLeaf ℝ q6 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q161 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q162 := @Cash.Proof.cLeaf ℝ q6 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q163 := Cash.Proof.both _ _ _ _ _ _ _ q161 q162 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q164 := Cash.Proof.both _ _ _ _ _ _ _ q163 q160 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             let q169 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                             let q170 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q169 (Cash.Proof.leaf
                                               ⟨0, 1, 0⟩ q46))
                                             have q171 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 (log q3))
                                             have q172 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q169
                                             have q173 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q174 := @Cash.Proof.left0 ℝ _ q33 q47 q169 Cash.Proof.z q47 q36 (@Cash.Proof.azl ℝ q6 q47)
                                             have q175 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q33 q47) (Cash.Proof.leaf
                                               ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q169 Cash.Proof.z q47 q47 q173 q174 (@Cash.Proof.azl ℝ q6 q47)
                                             have q176 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q7 q171 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q45) q53 q172 q175
                                             have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q44) rfl
                                             let q179 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                             have q187 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q169 _ q47 _ q169 q161 (@Cash.Proof.azr ℝ _ q169)) q172
                                             have q188 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q169) q49
                                             have q189 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q187 q188) (@Cash.Proof.aj ℝ _ _ q51)
                                             have q190 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                             have q191 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q49
                                             have q192 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q36 q190) q191
                                             have q193 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q49)
                                               (Cash.Proof.node q51 q32)
                                             have q194 := Cash.Proof.both _ _ _ _ _ _ _ q192 (@Cash.Proof.ajs ℝ q6 q32 q51) q193
                                             have q196 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                             have q197 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                             have q198 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                             have q199 := Cash.L.log2Lower _ _ q8 (Cash.Proof.left0 _ _ _ _ _ q197 q198)
                                             have q200 := Cash.Proof.both _ _ _ _ _ _ _ q197 q100 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q201 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q202 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q20 rfl
                                             have q203 := Cash.Proof.mulL _ _ _ _ _ _ q201 q202 (@Cash.Proof.aj ℝ _ _ _)
                                             have q204 := Cash.L.posScaleD _ _ _ 2 q196 q203 (Cash.L.negD _ _ 1 q200 (Cash.L.packD _ _ q199))
                                             have q205 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                             have q206 := Cash.Proof.both _ _ _ _ _ _ _ q82 q205 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q207 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                               ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q206 q204)
                                             have q208 := @Cash.Proof.hpos ℝ q6 (⟨3856230711050165620359, 0, 6249999999999⟩) rfl
                                             have q209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3856230711050165620359, 0, 6249999999999⟩) (⟨0, 3856230711050165620359, 6249999999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q210 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨3856230711050165620359, 0, 6249999999999⟩) (⟨111267298557001, 0, 124999⟩) q20 rfl
                                             have q211 := Cash.Proof.mulL _ _ _ _ _ _ q209 q210 (@Cash.Proof.aj ℝ _ _ _)
                                             let q213 := Cash.Proof.pre (log k.r) 1 Cash.Proof.eps
                                             let q214 := Cash.Proof.leaf ⟨1, 0, 0⟩ q213
                                             have q215 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                             let q216 := rexp (-4 * t)
                                             let q217 := Cash.Proof.pre (log q216) 1 Cash.Proof.eps
                                             let q218 := Cash.Proof.leaf ⟨0, 1, 0⟩ q217
                                             let q219 := Cash.Proof.node q214 q218
                                             have q220 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 k.r) (@Cash.Proof.normAtom ℝ q6 (log k.r))
                                             have q221 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q142)
                                             have q222 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q216 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q216) q144 (@Cash.Proof.ajs ℝ _ _ _)) (width s)
                                             have q223 := @Cash.Proof.cLeaf ℝ q6 q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             let q224 := Cash.Proof.pre q216 1 Cash.Proof.eps
                                             have q225 := @Cash.Proof.cLeaf ℝ q6 q224 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q226 := Cash.Proof.both _ _ _ _ _ _ _ q223 q225 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q227 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q216) (@Cash.Proof.normAtom ℝ q6 (log q216))
                                             have q228 := @Cash.Proof.cLeaf ℝ q6 q224 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q229 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q142) (Cash.Proof.leaf ⟨0, 1, 0⟩ q224) (Cash.Proof.leaf ⟨1, 0, 0⟩ q224) Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 0⟩ q142) q228 q149
                                             have q230 := @Cash.Proof.cLeaf ℝ q6 q217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             let q231 := Cash.Proof.leaf ⟨1, 0, 0⟩ q217
                                             have q232 := @Cash.Proof.left1 ℝ _ q214 q218 q231 Cash.Proof.z q214 q230 (@Cash.Proof.azr ℝ q6 q214)
                                             have q233 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q224)
                                             have q235 := fun (q212 : Cash.L.D q219 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q220 q227 q229 q232 _ _ 4 _ q221 q233 (Cash.L.negD _ _ 4 q226 (Cash.L.packD _ _ q222)) q212 (@Eq.refl Bool true)
                                             have q236 := @Cash.L.unpackD ℝ q6 q219 Cash.Proof.Kind.eq (Cash.L.refute _ _ q235)
                                             have q237 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q207 q208 q211) q236 (@Cash.Proof.right0 ℝ _ q214 q218 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q214 _ _
                                               (@Cash.Proof.aj ℝ _ _ q214) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q218))
                                             have q239 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                               ⟨0, 3856230711050165620359, 6249999999999⟩ Cash.Proof.eps)
                                             let q240 := Cash.Proof.node (Cash.Proof.leaf ⟨111267298557001, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q214
                                             have q241 := Cash.Proof.right0 _ _ _ _ _ q162 (@Cash.Proof.azl ℝ q6 q240)
                                             have q242 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3856230711050165620359, 6249999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                               (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q240
                                             have q243 := @Cash.Proof.aLeaf ℝ q6 q31 (⟨1, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 5, 0⟩) rfl
                                             let q244 := Cash.Proof.node q51 q218
                                             have q245 := @Cash.Proof.aj ℝ q6 q244 (Cash.Proof.leaf ⟨0, 5, 0⟩ q31)
                                             have q246 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q51 q218) q243 q245
                                             have q247 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3856230711050165620359, 6249999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                               (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q240) (Cash.Proof.node q244 (Cash.Proof.leaf ⟨0, 5, 0⟩ q31))
                                             have q248 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q239 q241 q242) q246 q247
                                             have q250 := @Cash.Proof.cLeaf ℝ q6 q213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q251 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log k.r)) q250
                                             have q252 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log k.r⁻¹)) q160
                                             let q253 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                                             have q254 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q213) q253
                                             have q255 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q251 q252 q254) (And.right (And.right (Cash.L.Rules.inv k.r)))
                                             have q256 := @Cash.Proof.cLeaf ℝ q6 q213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q257 := Cash.Proof.both _ _ _ _ _ _ _ q256 q62 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q258 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q214 q51) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q257 (Cash.L.packD _ _ q255))
                                             have q259 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q213) rfl
                                             have q260 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q50) rfl
                                             have q261 := Cash.Proof.heqMul _ _ _ q258 (Cash.Proof.mulL _ _ _ _ _ _ q259 q260 q254)
                                             have q262 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                             have q263 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                             have q264 := Cash.L.log2Upper _ _ q8 (Cash.Proof.left1 _ _ _ _ _ q110 q263)
                                             have q265 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q266 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q20 rfl
                                             have q267 := Cash.Proof.mulL _ _ _ _ _ _ q265 q266 (@Cash.Proof.aj ℝ _ _ _)
                                             have q268 := Cash.L.posScaleD _ _ _ 1 q262 q267 (Cash.L.packD _ _ q264)
                                             have q269 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                               ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q268
                                             have q270 := @Cash.Proof.hpos ℝ q6 (⟨3856230773550165620359, 0, 6249999999999⟩) rfl
                                             have q271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3856230773550165620359, 0, 6249999999999⟩) (⟨3856230773550165620359, 0, 6249999999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q272 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨3856230773550165620359, 0, 6249999999999⟩) (⟨0, 55633649377561, 62499⟩) q20 rfl
                                             have q273 := Cash.Proof.mulL _ _ _ _ _ _ q271 q272 (@Cash.Proof.aj ℝ _ _ _)
                                             have q274 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                             have q275 := Cash.Proof.both _ _ _ _ _ _ _ q230 q274 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q276 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                             have q277 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 4) q276
                                             have q278 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q6 q31) rfl
                                             have q279 := Cash.Proof.normMul _ _ _ _ _ q277 (@Cash.Proof.normAtom ℝ q6 t) q278
                                             have q280 := @Cash.Proof.cLeaf ℝ q6 q217 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q281 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q216)) q280
                                             have q282 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 4, 0⟩ q31) q218
                                             have q283 := @Cash.Proof.normSub ℝ _ (-4 * t) (log q216) (Cash.Proof.leaf ⟨0, 4, 0⟩ q31) q218 (Cash.Proof.node q218 (Cash.Proof.leaf ⟨0, 4, 0⟩ q31)) q279 q281 q282
                                             have q284 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q283 (And.right (Cash.L.Rules.exp (-4 * t)))
                                             have q285 := @Cash.L.negD ℝ _ (Cash.Proof.node q218 (Cash.Proof.leaf ⟨0, 4, 0⟩ q31)) (Cash.Proof.node q231 (Cash.Proof.leaf ⟨4, 0, 0⟩ q31)) 4 q275 (Cash.L.packD _ _ q284)
                                             have q286 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q231 (Cash.Proof.leaf ⟨4, 0, 0⟩ q31)) Cash.Proof.Kind.eq q285
                                             have q287 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q269 q270 q273) q286 (@Cash.Proof.aj ℝ _ _ _)
                                             have q288 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q261 q287 (@Cash.Proof.both ℝ _ _ q253 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                               (@Cash.Proof.right0 ℝ _ q231 _ q253 _ _ (@Cash.Proof.aj ℝ _ q253 q231) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                             have q289 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q31)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q84 q94)
                                             have q290 := Cash.Proof.hmul _ _ _ _ _ q289 (@Cash.Proof.hpos ℝ q6 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q95 q96 q97)
                                             have q291 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨3856230773550165620359, 0, 6249999999999⟩) (⟨0, 10, 0⟩) (⟨3856230711050165620359, 0, 6249999999999⟩) rfl
                                             let q292 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 55633649377561, 62499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q213)
                                             have q293 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨3856230711050165620359, 0, 6249999999999⟩ Cash.Proof.eps) q292
                                             have q294 := @Cash.Proof.aLeaf ℝ q6 q31 (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                             let q295 := Cash.Proof.node q253 q231
                                             have q296 := @Cash.Proof.aj ℝ q6 q295 (Cash.Proof.leaf ⟨5, 0, 0⟩ q31)
                                             have q297 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨3856230711050165620359, 0, 6249999999999⟩ Cash.Proof.eps) q292) (Cash.Proof.node q295 (Cash.Proof.leaf ⟨5, 0, 0⟩ q31))
                                             have q298 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q291 q293) (Cash.Proof.left1 _ _ _ _ _ q294 q296) q297
                                             have q299 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q288 q290 q298
                                             have q300 := Cash.Proof.both _ _ _ _ _ _ _ q160 q230 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q301 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                             have q302 := Cash.Proof.both _ _ _ _ _ _ _ q300 q301 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q303 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 3856230711050165620359, 6249999999999⟩) (⟨3856230711050165620359, 0, 6249999999999⟩) rfl
                                             have q304 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                             have q305 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨111267298557001, 0, 124999⟩) (⟨0, 55633649377561, 62499⟩)
                                               (⟨0, 198121, 124999⟩) rfl
                                             have q306 := Cash.Proof.both _ _ _ _ _ _ _ q305 q250 (@Cash.Proof.azr ℝ _ _)
                                             have q307 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 198121, 124999⟩
                                               (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                             have q308 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q303 q304) q306 q307
                                             have q309 := @Cash.Proof.azr ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                               ⟨0, 198121, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                             have q312 := fun (q1 : ¬q4 ≤ 6 * t) => have q121 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q120 (Cash.Proof.negLE _ _ _ q1) :); have q128 := (fun (q71 : Cash.L.D q64 6) =>
                                               Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q64) q72 q74 q125 _ _ 1 _ q71 q115 (Cash.L.packD _ _ q121) q126 (@Eq.refl Bool true) :);
                                               have q129 := (@Cash.L.weaken ℝ _ q64 1 3 rfl (Cash.L.refute _ _ q128) :); have q131 := (fun (q68 : Cash.L.D q70 4) => Cash.L.atZero _ _ q60 (@Cash.L.posScaleD ℝ _ q70 _ _ 4
                                               (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.mLeaf ℝ _ q69 _ q69 _ _ _ (@Cash.Proof.epsR ℝ _ q69) (@Eq.refl Bool true)) q68) q129 :); have q157 := (Cash.L.intersect _ _ _
                                               (Cash.L.refute _ _ q131) (Cash.L.refute _ _ q156) :); have q159 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) q158 (@Cash.L.weaken ℝ _ q70 1 3 rfl q157) :);
                                               have q166 := (fun (q43 : Cash.L.D q52 3) => Cash.L.orClash _ _ _ _ q67 q159 (Cash.L.negD _ _ _ q164 q43) :); have q167 := (@Cash.L.unpackD ℝ q6 q52 Cash.Proof.Kind.eq
                                               (Cash.L.refute _ _ q166) :); have q181 := (fun (q178 : Cash.L.D q179 6) => Cash.L.Product.conflict _ _ _ q133 _ _ _ q178 (Cash.L.refute _ _ q154) q157 rfl :);
                                               have q182 := (@Cash.L.weaken ℝ _ q179 1 3 rfl (Cash.L.refute _ _ q181) :); have q183 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) q177 q182 :); have q185 := (fun
                                               (q168 : Cash.L.D q170 3) => Cash.L.orClash _ _ _ _ q176 q183 (@Cash.L.negD ℝ _ q170 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q24 (@Cash.Proof.both ℝ _ q169 _ q33 q47 _ _ _ q29 q63
                                               (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q168) :); have q186 := (@Cash.L.unpackD ℝ q6 q170 Cash.Proof.Kind.eq (Cash.L.refute _ _ q185) :);
                                               have q195 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q42 (Cash.Proof.hadd _ _ _ _ _ q167 q186 q189) q194 :); have q238 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                               (@Cash.L.unpackD ℝ _ _ _ (Cash.L.packD _ _ q121)) q237 (@Cash.Proof.both ℝ _ q64 _ _ q218 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q64 _ _ (@Cash.Proof.aj ℝ _ q64 _) (@Cash.Proof.aj ℝ _ _ _))
                                               (@Cash.Proof.ajs ℝ _ _ q218) (@Cash.Proof.aj ℝ _ _ _)) :); have q249 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q195 q238 q248 :);
                                               have q310 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q249 q299 (Cash.Proof.both _ _ _ _ _ _ _ q308 q302 q309) :);
                                               have q311 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q310 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q173 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                               (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q311 :)
                                             exact Classical.byContradiction q312)
  unfold Kite.lag
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
   have q17 := fun (q1 : ¬(3 * D + rdLog K + 20) * log (3 * Nat.cast k.base.L / k.r) ≤ A * t) => have q3 : (10 : ℝ) ≤ t := ((large s) :); have q4 : (10 : ℝ) ≤ t := ((large s) :);
     have q6 : ((log (3 * Nat.cast k.base.L / k.r)) : ℝ) ≤ (6 * t) := (b :); have q7 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :); have q8 : (10 : ℝ) ≤ t := ((large s) :);
     have q9 : ((log (3 * Nat.cast k.base.L / k.r)) : ℝ) ≤ (6 * t) := (b :); have q10 : ((A * t) : ℝ) < ((3 * D + rdLog K + 20) * log (3 * Nat.cast k.base.L / k.r)) := ((not_le.mp q1) :);
     have q11 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :); have q12 : (10 : ℝ) ≤ t := ((large s) :); have q13 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :); have q14 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :);
     have q15 : ((log (3 * Nat.cast k.base.L / k.r)) : ℝ) ≤ (6 * t) := (b :);
     (lt_irrefl _ (by linear_combination a + 97 * d + (3 / 164) * (mul_nonneg (sub_nonneg.mpr a) (le_of_lt (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 1))
                        (sub_nonneg.mpr q3)))) + (1000 / 41) * q4 + (2231 / 820) * q6 + 2 * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < (2077 / 20))
                        (by norm_num : (0 : ℝ) < 1)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (97 / 20)) (sub_nonneg.mpr d))) (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 20)) (sub_nonneg.mpr a)) (mul_nonneg
                        (by norm_num : (0 : ℝ) ≤ (99 / 20)) (sub_nonneg.mpr q7))))) (sub_nonneg.mpr q8)) + (291 / 820) * (mul_nonneg (sub_nonneg.mpr d) (sub_nonneg.mpr q9)) + (97 / 820) * q10 + (50 / 41) * (mul_nonneg (sub_nonneg.mpr q11)
                        (sub_nonneg.mpr q12)) + (4559 / 41) * q13 + (97 / 820) * (mul_nonneg (sub_nonneg.mpr q14) (sub_nonneg.mpr q15)) : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q17)

end Shape

theorem Kite.starting_bound (k : Kite) :
    k.starting K ≤ rdLog K + 30 := by
  have b : k.base.p * log (3/k.base.p) ≤ 3 := by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := Wing.p k.base
                                                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                  let q4 := log (3 / q2)
                                                  let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                  let q7 := Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps
                                                  let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                  let q9 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                  have q10 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
                                                  have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 3) (@Cash.Proof.normAtom ℝ q5 (q2⁻¹)) q10
                                                  have q12 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 3 q2) q11) (@Cash.Proof.normAtom ℝ q5 q4)
                                                  let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                  have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                    (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Protocols.price k.base))
                                                  let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q9)
                                                  have q18 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                                  have q19 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                  have q20 := Cash.Proof.left0 _ _ _ _ _ q19 (@Cash.Proof.azl ℝ q5 q17)
                                                  have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                  have q22 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                                  have q23 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q21 q22
                                                  have q24 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q9)
                                                  have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                                  have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q4) q25
                                                  have q27 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                  have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 3) q27
                                                  have q29 := @Cash.Proof.ajs ℝ q5 q17 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps)
                                                  have q31 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q2 1 q9) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q32 := Cash.Proof.both _ _ _ _ _ _ _ q19 q31 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  have q33 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                  have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q2 1 q9)) (@Eq.refl Bool true)
                                                  have q35 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 2⟩ (Cash.Proof.pre q2 1 q9))
                                                  have q37 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q38 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q2 1 q9) (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                                  have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                  have q41 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) q17
                                                  have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q2 1 q9)) rfl
                                                  have q44 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q17) 1 Cash.Proof.eps)
                                                  have q46 := Cash.Proof.left1 _ _ _ _ _ q44 (@Cash.Proof.azr ℝ q5 q45)
                                                  let q47 := Cash.Proof.node q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                  have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
                                                  have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
                                                  have q54 := Cash.Proof.mulL _ _ _ _ _ _ q52 q53 (@Cash.Proof.aj ℝ _ _ q14)
                                                  have q55 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q56 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                                  have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  let q64 := Cash.Proof.node q14 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                    ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)))
                                                  have q65 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ q8 (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (q2⁻¹)))
                                                    (@Cash.Proof.normAtom ℝ q5 (log q2⁻¹))
                                                  have q66 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                    (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                  have q67 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q68 := Cash.Proof.both _ _ _ _ _ _ _ q44 q67 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  have q69 := Cash.Proof.left1 _ _ _ _ _ q68 (@Cash.Proof.azr ℝ q5 q14)
                                                  have q70 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q18 q65 q12 q10 q66 q69
                                                  have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
                                                  have q73 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
                                                  have q75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (q2⁻¹)) q75 (@Cash.Proof.azr ℝ q5 q8)
                                                  have q81 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q81
                                                  have q83 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                  have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q82 q83
                                                  have q87 := fun (q80 : q2 ≤ 0) => have q85 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 q80 :); have q86 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q85) (@Cash.L.negD ℝ _ _ _ 1 q81
                                                    (Cash.L.packD _ _ q15)) :); (Cash.L.botD _ q86 :)
                                                  have q88 := fun (q72 : Cash.L.D q8 6) => have q79 := (fun (q74 : 0 < q2⁻¹) => have q77 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q76 q74 :); have q78 := (Cash.L.intersect _ 1 _
                                                    (Cash.L.packD _ _ q77) q72 :); (Cash.L.botD _ q78 :) :); (Or.elim (And.left q73) q79 q87 :)
                                                  have q89 := @Cash.L.weaken ℝ _ q8 1 3 rfl (Cash.L.refute _ _ q88)
                                                  have q90 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q71 q89
                                                  have q91 := fun (q63 : Cash.L.D q64 3) => Cash.L.orClash _ _ _ _ q70 q90 q63
                                                  have q92 := @Cash.L.unpackD ℝ q5 q64 Cash.Proof.Kind.eq (Cash.L.refute _ _ q91)
                                                  have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
                                                  have q94 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                  have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                                                  have q96 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
                                                  have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q96 rfl
                                                  have q98 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                    ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)))
                                                  have q99 := Cash.Proof.mulL _ _ _ _ _ _ q93 (Cash.Proof.mulL _ _ _ _ _ _ q95 q97 q66) q98
                                                  let q102 := Cash.Proof.node (Cash.Proof.node q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                    (Cash.L.Lg q14) 1 Cash.Proof.eps))
                                                  have q103 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (log q2))
                                                  have q104 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps))
                                                  have q105 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q106 := Cash.Proof.left1 _ _ _ _ _ q105 (@Cash.Proof.azr ℝ q5 q45)
                                                  have q107 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q108 := Cash.Proof.both _ _ _ _ _ _ _ q106 q107 (@Cash.Proof.azr ℝ q5 q45)
                                                  have q109 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q103 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q14) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q17) q25 q104 q108
                                                  have q113 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
                                                  have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                                                  have q115 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg q17) 1 Cash.Proof.eps)
                                                  have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q115 (@Eq.refl Bool true)
                                                  have q117 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q17) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps))
                                                  have q118 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps)
                                                  have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q118 (@Eq.refl Bool true)
                                                  have q120 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q17) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                    (log q2) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps))
                                                  have q121 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q116 q114 q117) q119 q120
                                                  have q122 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q2)) q122
                                                  have q124 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q125 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q2⁻¹)) q124
                                                  have q126 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                  have q127 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q123 q125 q126) (And.right (And.right (Cash.L.Rules.inv q2)))
                                                  have q128 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q105 q67 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.packD _ _ q127)
                                                  have q129 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                    (log q2⁻¹) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q128
                                                  have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q113 rfl
                                                  have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q96 rfl
                                                  have q132 := Cash.Proof.heqMul _ _ _ q129 (Cash.Proof.mulL _ _ _ _ _ _ q130 q131 q126)
                                                  have q135 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q136 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q137 := Cash.Proof.both _ _ _ _ _ _ _ q135 q136 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  have q139 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q140 := Cash.Proof.both _ _ _ _ _ _ _ q139 q107 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
                                                  have q144 := Cash.Proof.mulL _ _ _ _ _ _ q71 q143 (@Cash.Proof.aj ℝ _ _ _)
                                                  let q147 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 3, 0⟩ q7)
                                                  have q149 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                  have q150 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q151 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨3, 0, 0⟩ q7)
                                                  have q152 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q71 (Cash.L.refute _ _ q88)
                                                  have q153 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                  have q154 := Cash.Proof.both _ _ _ _ _ _ _ q37 q153 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  have q158 := @Cash.Proof.azr ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3, 0, 0⟩ q7))
                                                  have q162 := Cash.Proof.both _ _ _ _ _ _ _ q154 q139 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  have q163 := Cash.L.linkNeg _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.both ℝ _ _ q14 _ _ _ _ _ q153 q139 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
                                                  have q164 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨3, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                  have q165 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q150 q151) q164
                                                  have q166 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ q7) q14)) 1 Cash.Proof.eps))
                                                  have q167 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ q7) q14)) 1 Cash.Proof.eps))
                                                  have q169 := fun (q1 : ¬q2 * q4 ≤ 3) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q26 q28 q29) (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                    have q36 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q35) (Cash.L.negD _ _ 1 q32 (Cash.L.packD _ _ q30)) :);
                                                    have q43 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q40 q42 q41) (Cash.L.negD _ _ _ q39 q36) :); have q49 := (fun
                                                    (q16 : Cash.L.D q17 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q17) q18 q20 q46 _ _ _ _ q16 q23 q43 (@Cash.L.topD ℝ q5 q47)
                                                    (@Eq.refl Bool true) :); have q51 := (fun (q13 : Cash.L.D q14 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q9 _ _ _ _ (@Cash.Proof.preL ℝ _ q2 _ q9 q9 1
                                                    (@Cash.Proof.epsL ℝ _ q9)) rfl) 1 _ _ (Cash.L.packD _ _ q15) q13 (Cash.L.refute _ _ q49) rfl :); have q61 := (fun (q59 : Cash.L.D q47 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                    (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q17) q18 q20 q46 _ _ _ _ (@Cash.L.topD ℝ q5 q17) q23 q43 q59 rfl :); have q62 := (@Cash.L.unpackD ℝ q5 q47 Cash.Proof.Kind.gt
                                                    (Cash.L.refute _ _ q61) :); have q100 := (Cash.Proof.hadd _ _ _ _ _ q62 (Cash.Proof.heqMul _ _ _ q92 q99) (@Cash.Proof.both ℝ _ q45 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q45 _)
                                                    (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q44 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q110 := (@Cash.L.weaken ℝ _ q17 1 3 rfl (Cash.L.refute _ _ q49) :); have q111 := (fun
                                                    (q101 : Cash.L.D q102 3) => Cash.L.orClash _ _ _ _ q109 q110 q101 :); have q112 := (@Cash.L.unpackD ℝ q5 q102 Cash.Proof.Kind.eq (Cash.L.refute _ _ q111) :);
                                                    have q133 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q112 q121) q132 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q122 (@Cash.Proof.azr ℝ _ _))
                                                    (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q134 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q100 q133 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                    (@Cash.Proof.left0 ℝ _ q45 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q124 (@Cash.Proof.azr ℝ _ _))
                                                    (@Cash.Proof.aj ℝ _ _ _)) :); have q138 := (Cash.L.negD _ _ 1 q137 (Cash.L.packD _ Cash.Proof.Kind.gt q134) :); have q142 := (fun (q6 : Cash.L.D (Cash.Proof.node q8 (Cash.Proof.leaf
                                                    ⟨0, 1, 2⟩ q9)) 5) => have q58 := (Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q54 (Cash.L.negD _ _ _ q57 q6) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                    (@Cash.L.linkAtom ℝ _ _ _) q12 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                    (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) _ _ _ 1 (Cash.L.refute _ _ q51) (@Cash.L.posScaleD ℝ _ q8 _ _ 7 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl)
                                                    (@Cash.Proof.mLeaf ℝ _ q7 _ q7 _ _ _ (@Cash.Proof.epsR ℝ _ q7) (@Eq.refl Bool true)) (@Cash.L.topD ℝ _ q8)) q58 (Cash.L.negD _ _ 2 q140 q138) rfl :) :);
                                                    have q145 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q144 (Cash.L.refute _ _ q142) :); have q156 := (fun (q148 : Cash.L.D q147 5) =>
                                                    Cash.L.OrderBox.conflict _ _ _ _ _ _ q12 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q150 q151) (@Cash.Proof.azr ℝ q5 q14) _ _ 6 _ q152 q149
                                                    (Cash.L.negD _ _ _ q154 q148) (Cash.L.refute _ _ q51) (@Eq.refl Bool true) :); have q157 := (@Cash.L.weaken ℝ _ q147 2 3 rfl (Cash.L.refute _ _ q156) :); have q161 := (fun (q146 : Cash.L.D
                                                    (Cash.Proof.node q147 q14) 5) => have q159 := (Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ q147 q14 _ _ _ _ _ q154 q139 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q146 :);
                                                    (Cash.L.tangent _ _ _ _ q12 (Cash.Proof.left0 _ _ _ _ _ q150 q151) (Cash.Proof.left1 _ _ _ _ _ q135 q158) q152 (Cash.L.negD _ _ _ q154 q157) q159 :) :);
                                                    (Cash.L.OrderBox.conflict _ _ _ _ _ _ q163 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q165 q166 _ 1 1 _ q145 q22 (Cash.L.negD _ _ _ q162 (Cash.L.refute _ _ q161)) q167
                                                       (@Eq.refl Bool true) :)
                                                  exact Classical.byContradiction q169)
  have p : k.base.p + 16*k.r ≤ 2 := by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                        have q10 := fun (q1 : ¬Wing.p k.base + 16 * k.r ≤ 2) => have q4 : ((Wing.p k.base) : ℝ) ≤ 1 := ((And.right (And.right (spread k))) :); have q5 : (0 : ℝ) < k.r := ((And.left (spread k)) :);
                                          have q6 : (2 : ℝ) < (Wing.p k.base + 16 * k.r) := ((not_le.mp q1) :); have q8 : (k.r : ℝ) ≤ (Wing.p k.base / 10000) := ((And.left (And.right (spread k))) :);
                                          (lt_irrefl _ (by linear_combination q4 + 4992 * q5 + (1 / 2) * q6 + 5000 * q8 : (0 : ℝ) < 0) :)
                                        exact Classical.byContradiction q10)
  unfold starting
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 28)
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
   have q10 := fun (q1 : ¬(Wing.p k.base + 16 * k.r) * (rdLog K / 2) + 10 * Wing.p k.base * log (3 / Wing.p k.base) ≤ rdLog K + 30) => have q3 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :);
     have q4 : ((Wing.p k.base) : ℝ) ≤ 1 := ((And.right (And.right (spread k))) :); have q5 : (0 : ℝ) < k.r := ((And.left (spread k)) :); have q7 : (k.r : ℝ) ≤ (Wing.p k.base / 10000) := ((And.left (And.right (spread k))) :);
     have q8 : ((rdLog K + 30) : ℝ) < ((Wing.p k.base + 16 * k.r) * (rdLog K / 2) + 10 * Wing.p k.base * log (3 / Wing.p k.base)) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sub_nonneg.mpr q4) (mul_pos (by norm_num : (0 : ℝ) < 4992) (sub_pos.mpr q5))) (mul_nonneg
                        (by norm_num : (0 : ℝ) ≤ 5000) (sub_nonneg.mpr q7))))) + 10 * b + q8 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q10)

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
