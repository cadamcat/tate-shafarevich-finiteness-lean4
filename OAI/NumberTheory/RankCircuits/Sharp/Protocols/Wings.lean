-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Chest
public import OAI.NumberTheory.RankCircuits.Sharp.LP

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


/-- One operating band. -/
structure Wing where
  b : Band
  m : ℕ
  L : ℕ
  a : ℝ
  scale : Encoder.Scale m L a
  fit : Encoder.Fit a b

variable (t : Wing)

/-- The high band. -/
def Wing.high := t.b.scale t.L
/-- Low price. -/
def Wing.p := t.a*t.b.mu
/-- High price. -/
def Wing.q := Encoder.rate t.m t.L t.a t.b

theorem mL : (1:ℝ) ≤ t.m ∧ (t.m:ℝ) ≤ t.L ∧ (t.L:ℝ) ≤ 2*t.m := by
  have h := t.scale
  exact ⟨by exact_mod_cast h.pos,by exact_mod_cast h.lower,by exact_mod_cast h.upper⟩

theorem Lm : (t.m:ℝ) ≤ t.L := (mL t).2.1

theorem span : 0 < t.a ∧ t.a/2 ≤ t.b.a ∧ t.b.b ≤ 2*t.a ∧ t.b.b ≤ (17/10)*t.b.a :=
  ⟨t.scale.freq,t.fit.lower,t.fit.upper,t.fit.ratio⟩

instance : NeZero t.L := ⟨by (set_option backward.isDefEq.respectTransparency false in
                              let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                              let q4 : ℝ := Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps
                              let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                              have q6 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q7 := Cash.Proof.left0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q3 q5)
                              have q8 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                              have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q9
                              have q11 := @Cash.Proof.ajs ℝ q3 q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                              have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q10 q11
                              have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left (mL t))
                              have q14 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q15 := Cash.Proof.both _ _ _ _ _ _ _ q6 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                              have q16 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q17 := Cash.Proof.both _ _ _ _ _ _ _ q9 q16 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                              have q18 := Cash.L.negD _ _ 6 q17 (Cash.L.negD _ _ 5 q15 (Cash.L.packD _ _ q13))
                              have q20 := fun (q2 : Cash.L.D q5 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q7
                                (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q8 q18 (@Cash.L.topD ℝ _ _) rfl
                              let q21 : ℝ := Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps
                              have q22 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q24 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) q24
                              have q26 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                              have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNatZero ℝ q3) q25 q26
                              have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) (@Cash.Proof.normNeg ℝ _ _ q5 _ (@Cash.Proof.normAtom ℝ q3
                                (Nat.cast t.m)) q14) (@Cash.Proof.ajs ℝ _ _ _)) (Lm t)
                              have q30 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ q5 _ _ _ _ q16 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q29)
                              have q31 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
                              have q32 := @Cash.Proof.left1 ℝ _ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) Cash.Proof.z q5 q22 (@Cash.Proof.azr ℝ q3 q5)
                              let q33 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)) 1 Cash.Proof.eps
                              have q34 := @Cash.Proof.cLeaf ℝ q3 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q35 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
                              have q36 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
                              have q37 := @Cash.Proof.cLeaf ℝ q3 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q38 := @Cash.Proof.cLeaf ℝ q3 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q39 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) Cash.Proof.z Cash.Proof.z Cash.Proof.z q37 q38
                                (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                              have q40 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35))
                              have q42 := fun (q1 : ¬t.L ≠ 0) => have q23 := (@Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq t.L 0 (Classical.byContradiction q1) :); have q28 := (Cash.L.packD _ _
                                (Cash.Proof.certify _ _ _ _ q27 q23) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) q31 q32 (Cash.Proof.left0 _ _ _ _ _ q34 q36) _ 4 6 7 (Cash.L.refute _ _ q20)
                                                                            (Cash.L.negD _ _ 4 q22 q28) q30 (Cash.L.negD _ _ _ q39 q40) (@Eq.refl Bool true) :)
                              exact Classical.byContradiction q42)⟩


set_option maxHeartbeats 4000000 in
theorem band_ell (b : Band) : b.a * b.mu ≤ b.ell ∧ b.ell ≤ b.b * b.mu := by
  unfold Band.mu Band.ell
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := b.a⁻¹
                      let q3 := log (b.b / b.a)
                      let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let q6 := Cash.Proof.pre b.b⁻¹ 1 Cash.Proof.eps
                      let q7 := Cash.Proof.pre b.a 1 q6
                      let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                      let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                      let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                      let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                      let q12 := Cash.Proof.node q8 q11
                      have q13 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q14 := Cash.Proof.left0 _ _ _ _ _ q13 (@Cash.Proof.azl ℝ q5 q9)
                      have q16 := Cash.Proof.preL b.a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
                      have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                      have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      let q19 := Cash.Proof.pre b.a 1 Cash.Proof.eps
                      have q20 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
                      have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) q18 q20
                      have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Band.pos b)
                      have q24 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 b.b))
                      let q30 := Cash.Proof.pre b.b 1 Cash.Proof.eps
                      have q31 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 b.b) q31
                      have q33 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                      have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q32 q33
                      have q37 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q38 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
                      have q39 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q40 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q42 := Cash.Proof.both _ _ _ _ _ _ _ q37 q31 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q43 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.b) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) q39) (@Cash.Proof.ajs ℝ _ _ _))
                        (Band.lt b)
                      have q44 := Cash.L.negD _ _ 2 q41 (Cash.L.negD _ _ 1 q42 (Cash.L.packD _ _ q43))
                      have q45 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 b.b) (@Cash.Proof.normAtom ℝ q5 (log b.b))
                      have q46 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) (@Cash.Proof.normAtom ℝ q5 (log b.a))
                      let q47 := Cash.Proof.pre (log b.a) 1 Cash.Proof.eps
                      have q48 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q49 := Cash.Proof.pre (log b.b) 1 Cash.Proof.eps
                      let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                      have q51 := Cash.Proof.left1 _ _ _ _ _ q48 (@Cash.Proof.azr ℝ q5 q50)
                      let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
                      have q54 := fun (q36 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q45 q46 (Cash.Proof.left0 _ _ _ _ _ q37 q38) q51 _ 1 1 _ q36 (Cash.L.packD _ _ q22) q44 (@Cash.L.topD ℝ q5
                        (Cash.Proof.node q50 q52)) (@Eq.refl Bool true)
                      have q56 := fun (q29 : b.b ≤ 0) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 q29 :); have q55 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q35) (Cash.L.negD _ _ _ q31 (Cash.L.refute _ _ q54)) :);
                        (Cash.L.botD _ q55 :)
                      have q57 := fun (q23 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) 6) => have q28 := (fun (q25 : 0 < b.b⁻¹) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
                        (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5)
                        (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q25 :); have q27 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q26) q23 :); (Cash.L.botD _ q27 :) :); (Or.elim (And.left q24) q28 q56 :)
                      have q59 := fun (q15 : Cash.L.D q9 6) => Cash.L.Product.conflict _ _ _ q17 1 _ _ (Cash.L.packD _ _ q22) (Cash.L.refute _ _ q57) q15 rfl
                      have q60 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q61 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q62 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                      have q64 := @Cash.Proof.both ℝ _ q8 q11 q9 q63 Cash.Proof.z Cash.Proof.z Cash.Proof.z q61 q62 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q65 := Cash.Proof.both _ _ _ _ _ _ _ q60 q64 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q67 := fun (q4 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q12) 1) => Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) q14 (@Cash.Proof.left1 ℝ _ _ _ q11 q9 _
                        (@Cash.Proof.left1 ℝ _ q9 _ q11 _ q9 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) (@Cash.Proof.aj ℝ _ _ q9)) (Cash.L.refute _ _ q59) (Cash.L.negD _ _ _ q65 q4)
                      have q68 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q9 q63)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q65 (Cash.L.refute _ _ q67))
                      let q70 := Cash.Proof.pre q2 1 Cash.Proof.eps
                      let q71 := Cash.Proof.pre b.a 1 q70
                      let q72 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q71)
                      have q73 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 b.a))
                      have q75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) q39
                      have q76 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
                      have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q75 q76
                      have q79 := Cash.L.negD _ _ _ q39 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q22))
                      have q81 := fun (q74 : b.a = 0) => have q78 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q77 q74 :); have q80 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q78) q79 :); (Cash.L.botD _ q80 :)
                      have q83 := Cash.Proof.preL b.a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q70)
                      have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                      have q85 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) (@Cash.Proof.normAtom ℝ q5 b.a) (@Cash.Proof.normAtom ℝ q5 q2)
                      have q86 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) q85 q84
                      have q87 := @Cash.Proof.cLeaf ℝ q5 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q71
                      have q89 := @Cash.Proof.normNeg ℝ _ (b.a * b.a⁻¹) q88 (Cash.Proof.leaf ⟨0, 1, 0⟩ q71) q86 q87
                      have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q89 (@Cash.Proof.aj ℝ _ _ _)
                      have q94 := fun (q69 : Cash.L.D q72 3) => have q93 := (fun (q82 : b.a * b.a⁻¹ = 1) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q90 q82 :); have q92 := (Cash.L.intersect _ 4 _
                        (Cash.L.packD _ _ q91) q69 :); (Cash.L.botD _ q92 :) :); (Or.elim (And.right (And.right q73)) q81 q93 :)
                      have q95 := @Cash.L.unpackD ℝ q5 q72 Cash.Proof.Kind.eq (Cash.L.refute _ _ q94)
                      have q96 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log b.a)) q96
                      let q98 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
                      have q99 := @Cash.Proof.cLeaf ℝ q5 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q2)) q99
                      let q101 := Cash.Proof.leaf ⟨0, 1, 0⟩ q98
                      have q102 := Cash.Proof.normSub _ _ _ _ _ q97 q100 (@Cash.Proof.ajs ℝ q5 q52 q101)
                      have q103 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q102 (And.right (And.right (Cash.L.Rules.inv b.a)))
                      have q104 := @Cash.Proof.cLeaf ℝ q5 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q105 := Cash.Proof.both _ _ _ _ _ _ _ q104 q48 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q98
                      have q107 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q106 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q105 (Cash.L.packD _ _ q103))
                      have q108 := Cash.Proof.hadd _ _ _ _ _ q95 q107 (@Cash.Proof.right0 ℝ _ q106 _ q72 _ _ (@Cash.Proof.left1 ℝ _ _ _ q106 _ _ (@Cash.Proof.aj ℝ _ _ q106) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                      have q109 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (b.b⁻¹)) q109
                      have q111 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                      have q112 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q110 q111
                      have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 rfl
                      have q114 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q88 q8 (Cash.Proof.node q88 q8) q84 q113 (@Cash.Proof.aj ℝ q5 q88 q8)
                      have q115 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.a) q112 q114
                      let q116 := Cash.Proof.pre q3 1 Cash.Proof.eps
                      have q117 := @Cash.Proof.cLeaf ℝ q5 q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q117
                      let q119 := Cash.Proof.leaf ⟨0, 1, 0⟩ q116
                      have q120 := @Cash.Proof.aj ℝ q5 q88 (Cash.Proof.node q8 q119)
                      have q121 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q8 q119) q120
                      have q123 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q124 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log b.b)) q123
                      let q125 := Cash.Proof.pre (log b.b⁻¹) 1 Cash.Proof.eps
                      have q126 := @Cash.Proof.cLeaf ℝ q5 q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q127 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log b.b⁻¹)) q126
                      let q128 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
                      let q129 := Cash.Proof.leaf ⟨0, 1, 0⟩ q125
                      have q130 := Cash.Proof.normSub _ _ _ _ _ q124 q127 (@Cash.Proof.ajs ℝ q5 q128 q129)
                      have q131 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q130 (And.right (And.right (Cash.L.Rules.inv b.b)))
                      have q132 := @Cash.Proof.cLeaf ℝ q5 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q133 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q134 := Cash.Proof.both _ _ _ _ _ _ _ q132 q133 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q125
                      have q136 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q135 q50) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q134 (Cash.L.packD _ _ q131))
                      let q138 := Cash.Proof.node q106 (Cash.Proof.node q50 q119)
                      have q139 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q30)
                      have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 rfl
                      have q141 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b.b) q85 q140
                      have q142 := Eq.trans (@Cash.Rules.div_rule ℝ q5 b.b b.a) q141
                      have q143 := Cash.L.linkGiven _ _ _ q142 (@Cash.Proof.normAtom ℝ q5 q3)
                      have q144 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q45 (@Cash.L.linkGiven ℝ _ _ q2 _ q106 (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (log q2))) q143 q140 (@Cash.Proof.ajs ℝ q5 q50 q106)
                        (@Cash.Proof.both ℝ _ q101 _ q106 q50 _ _ _ q104 (@Cash.Proof.left0 ℝ _ q128 _ q50 _ _ q133 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
                      let q146 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q30)
                      have q155 := fun (q152 : b.a ≤ 0) => have q153 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q77 q152 :); have q154 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q153) (Cash.L.negD _ _ 1 q39
                        (Cash.L.packD _ _ q22)) :); (Cash.L.botD _ q154 :)
                      have q156 := fun (q147 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) 6) => have q151 := (fun (q148 : 0 < b.a⁻¹) => have q149 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q85
                        (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q148 :); have q150 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q149) q147 :);
                        (Cash.L.botD _ q150 :) :); (Or.elim (And.left q73) q151 q155 :)
                      have q158 := fun (q145 : Cash.L.D q146 6) => Cash.L.Product.conflict _ _ _ q140 _ _ _ (Cash.L.refute _ _ q54) (Cash.L.refute _ _ q156) q145 rfl
                      have q159 := @Cash.L.weaken ℝ _ q146 1 3 rfl (Cash.L.refute _ _ q158)
                      have q160 := @Cash.Proof.cLeaf ℝ q5 q116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q161 := Cash.Proof.leaf ⟨1, 0, 0⟩ q116
                      have q162 := @Cash.Proof.both ℝ _ q50 q119 q128 q161 Cash.Proof.z Cash.Proof.z Cash.Proof.z q123 q160 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q163 := Cash.Proof.both _ _ _ _ _ _ _ q99 q162 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q165 := fun (q137 : Cash.L.D q138 3) => Cash.L.orClash _ _ _ _ q144 q159 (Cash.L.negD _ _ _ q163 q137)
                      have q166 := @Cash.L.unpackD ℝ q5 q138 Cash.Proof.Kind.eq (Cash.L.refute _ _ q165)
                      have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q98) rfl
                      have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q49) rfl
                      have q169 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q116) (@Eq.refl Bool true)
                      have q170 := @Cash.Proof.mulL ℝ _ q50 q119 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q128 q161 (Cash.Proof.node q128 q161) q168 q169 (@Cash.Proof.aj ℝ q5 q128 q161)
                      have q171 := @Cash.Proof.aj ℝ q5 q101 (Cash.Proof.node q128 q161)
                      have q172 := Cash.Proof.heqMul _ _ _ q166 (Cash.Proof.mulL _ _ _ _ _ _ q167 q170 q171)
                      let q174 := Cash.Proof.node q135 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) q63)
                      have q175 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q46 (@Cash.L.linkGiven ℝ _ _ _ _ q135 (@Cash.Proof.normAtom ℝ q5 (b.b⁻¹)) (@Cash.Proof.normAtom ℝ q5 (log b.b⁻¹))) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) q17
                        (@Cash.Proof.ajs ℝ _ _ q135) (@Cash.Proof.both ℝ _ q129 _ q135 _ _ q11 q11 q132 (@Cash.Proof.left0 ℝ _ q52 q11 _ _ q11 q48 (@Cash.Proof.azl ℝ _ q11)) (@Cash.Proof.azl ℝ _ q11))
                      have q176 := @Cash.L.weaken ℝ _ q9 1 3 rfl (Cash.L.refute _ _ q59)
                      have q177 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q178 := Cash.Proof.both _ _ _ _ _ _ _ q96 q177 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q179 := Cash.Proof.both _ _ _ _ _ _ _ q126 q178 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q181 := fun (q173 : Cash.L.D q174 3) => Cash.L.orClash _ _ _ _ q175 q176 (Cash.L.negD _ _ _ q179 q173)
                      have q182 := @Cash.L.unpackD ℝ q5 q174 Cash.Proof.Kind.eq (Cash.L.refute _ _ q181)
                      have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q125) rfl
                      have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q47) rfl
                      have q185 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
                      have q186 := Cash.Proof.mulL _ _ _ _ _ _ q184 q185 (@Cash.Proof.aj ℝ q5 q52 q11)
                      let q187 := Cash.Proof.node q52 q11
                      have q188 := Cash.Proof.mulL _ _ _ _ _ _ q183 q186 (@Cash.Proof.aj ℝ q5 q129 q187)
                      let q189 := Cash.Proof.node q161 q11
                      have q190 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q161 q11) (@Cash.Proof.aj ℝ q5 q52 q189)
                      let q191 := Cash.Proof.node q129 q128
                      let q192 := Cash.Proof.node q52 q189
                      have q193 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q128 q129) q190 (@Cash.Proof.aj ℝ q5 q191 q192)
                      have q194 := @Cash.Proof.aj ℝ q5 q101 (Cash.Proof.node q191 q192)
                      have q195 := Cash.Proof.hadd _ _ _ _ _ q172 (Cash.Proof.heqMul _ _ _ q182 q188) (Cash.Proof.left1 _ _ _ _ _ q193 q194)
                      have q196 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q136 q195 (@Cash.Proof.right1 ℝ _ q101 _ _ q192 _ (@Cash.Proof.right0 ℝ _ q191 q192 _ _ q192 (@Cash.Proof.both ℝ _ q135 q50 q129 q128 _ _ _ q126 q123
                        (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ q192)) (@Cash.Proof.aj ℝ _ q101 q192))
                      have q197 := @Cash.Proof.right0 ℝ _ q161 q11 q119 Cash.Proof.z q11 q160 (@Cash.Proof.azl ℝ q5 q11)
                      have q198 := @Cash.Proof.right1 ℝ _ q52 q189 q119 q11 q187 q197 (@Cash.Proof.aj ℝ q5 q52 q11)
                      have q199 := @Cash.Proof.left1 ℝ _ q8 q119 q192 q187 (Cash.Proof.node q8 q187) q198 (@Cash.Proof.aj ℝ q5 q8 q187)
                      have q200 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q88 q101) (Cash.Proof.node q8 q187)
                      have q201 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q88 q101) q199 q200
                      have q203 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q12
                      have q204 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                      have q205 := @Cash.Proof.cLeaf ℝ q5 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q206 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q71) q106 q88 q101 Cash.Proof.z Cash.Proof.z Cash.Proof.z q205 q99 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q207 := Cash.Proof.right0 _ _ _ _ _ q96 (@Cash.Proof.azl ℝ q5 q11)
                      have q208 := Cash.Proof.right1 _ _ _ _ _ q207 (@Cash.Proof.aj ℝ q5 q8 q11)
                      have q209 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q206 q204) q208 q203
                      have q212 := fun (q1 : ¬b.a * (q2 - b.b⁻¹) ≤ q3) => have q122 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q115 q118 q121) (@Cash.Proof.negLE ℝ _ _ q3 q1) :);
                        have q202 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q122)) q196 q201 :); have q210 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q108 q202 q209 :);
                        have q211 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q68 q210 (@Cash.Proof.both ℝ _ _ _ _ q12 _ _ _ q13 (@Cash.Proof.both ℝ _ q9 q63 q8 q11 _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _ (@Eq.refl Bool true)) q177
                        (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q211 :)
                      exact Classical.byContradiction q212)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := log (b.b / b.a)
                      let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let q5 := Cash.Proof.pre b.a⁻¹ 1 Cash.Proof.eps
                      let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
                      have q7 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ q4 (b.a⁻¹))
                      have q8 := Cash.Proof.preL b.b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                      have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                      have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) q7 q9
                      have q11 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 b.b b.a) q10) (@Cash.Proof.normAtom ℝ q4 q2)
                      let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b.b 1 q5)
                      let q15 := Cash.Proof.pre b.b 1 Cash.Proof.eps
                      let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                      let q17 := Cash.Proof.pre b.a 1 Cash.Proof.eps
                      have q18 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q19 := Cash.Proof.left0 _ _ _ _ _ q18 (@Cash.Proof.azl ℝ q4 q16)
                      have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q21 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
                      have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) q20 q21
                      have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (Band.pos b)
                      have q24 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q25 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q27 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q28 := Cash.Proof.both _ _ _ _ _ _ _ q18 q27 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q16 _ _ (@Cash.Proof.normAtom ℝ q4 b.b) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) q24)
                        (@Cash.Proof.ajs ℝ _ q16 _)) (Band.lt b)
                      have q30 := Cash.L.negD _ _ 2 q26 (Cash.L.negD _ _ 1 q28 (Cash.L.packD _ _ q29))
                      have q31 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) (@Cash.Proof.normAtom ℝ q4 (log b.b))
                      have q32 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ q4 (log b.a))
                      have q33 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q34 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b.b) 1 Cash.Proof.eps))
                      have q35 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b.b) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps)))
                      have q37 := fun (q14 : Cash.L.D q16 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q31 q32 q19 (Cash.Proof.left1 _ _ _ _ _ q33 q34) _ 1 1 _ q14 (Cash.L.packD _ _ q23) q30 q35 (@Eq.refl Bool true)
                      have q39 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 b.a))
                      have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) q24
                      have q46 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                      have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q45 q46
                      have q50 := fun (q44 : b.a ≤ 0) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 q44 :); have q49 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q48) (Cash.L.negD _ _ 1 q24 (Cash.L.packD _ _ q23)) :);
                        (Cash.L.botD _ q49 :)
                      have q51 := fun (q38 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) 6) => have q43 := (fun (q40 : 0 < b.a⁻¹) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q7
                        (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q40 :); have q42 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q41) q38 :);
                        (Cash.L.botD _ q42 :) :); (Or.elim (And.left q39) q43 q50 :)
                      have q53 := fun (q12 : Cash.L.D q13 6) => Cash.L.Product.conflict _ _ _ q9 _ _ _ (Cash.L.refute _ _ q37) (Cash.L.refute _ _ q51) q12 rfl
                      have q54 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q55 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b.b 1 q5) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q56 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q58 := Cash.Proof.both _ _ _ _ _ _ _ q54 q57 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q60 := fun (q3 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b.b 1 q5)) q6)) 1) => Cash.L.tangentWeak _ _ _ _ q11
                        (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ q6 _ _ (@Cash.Proof.left1 ℝ _ _ _ q6 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                        (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) (Cash.L.refute _ _ q53) (Cash.L.negD _ _ _ q58 q3)
                      have q61 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)))) Cash.Proof.Kind.ge
                        (Cash.L.negD _ _ _ q58 (Cash.L.refute _ _ q60))
                      let q63 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b.b 1 (Cash.Proof.pre b.b⁻¹ 1 Cash.Proof.eps)))
                      have q64 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 b.b))
                      have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) q27
                      have q67 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                      have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q66 q67
                      have q70 := @Cash.L.weaken ℝ _ q16 1 3 rfl (Cash.L.refute _ _ q37)
                      have q72 := fun (q65 : b.b = 0) => have q69 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q68 q65 :); have q71 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q69) (Cash.L.negD _ _ _ q27 q70) :); (Cash.L.botD _ q71 :)
                      have q74 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) (@Cash.Proof.normAtom ℝ q4 b.b) (@Cash.Proof.normAtom ℝ q4 (b.b⁻¹))
                      have q75 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre b.b⁻¹ 1 Cash.Proof.eps)
                      have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL b.b _ _ _ 1 q75) rfl
                      have q77 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) q74 q76
                      have q78 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b.b 1 (Cash.Proof.pre b.b⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q77 q78) (@Cash.Proof.aj ℝ _ _ _)
                      have q83 := fun (q62 : Cash.L.D q63 3) => have q82 := (fun (q73 : b.b * b.b⁻¹ = 1) => have q80 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q79 q73 :); have q81 := (Cash.L.intersect _ 4 _
                        (Cash.L.packD _ _ q80) q62 :); (Cash.L.botD _ q81 :) :); (Or.elim (And.right (And.right q64)) q72 q82 :)
                      have q84 := @Cash.L.unpackD ℝ q4 q63 Cash.Proof.Kind.eq (Cash.L.refute _ _ q83)
                      have q85 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b.b⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q86 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (b.b⁻¹)) q85
                      have q87 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b.b⁻¹ 1 Cash.Proof.eps))
                      have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (b.a⁻¹)) q86 q87
                      have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL b.b _ _ _ 1 q75) rfl
                      have q90 := @Cash.Proof.ajs ℝ q4 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b.b 1 (Cash.Proof.pre b.b⁻¹ 1 Cash.Proof.eps)))
                      have q91 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) q88 (Cash.Proof.mulR _ _ _ _ _ _ q9 q89 q90)
                      have q92 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b.b 1 (Cash.Proof.pre b.b⁻¹ 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q93 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b.b 1 q5) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q94 := Cash.Proof.both _ _ _ _ _ _ _ q92 q93 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q95 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q91 q94) (@Cash.Proof.right1 ℝ _ _ _ q6 _ _ (@Cash.Proof.ajs ℝ _ q6 _) (@Cash.Proof.aj ℝ _ _ _))
                      have q99 := fun (q1 : ¬q2 ≤ b.b * (b.a⁻¹ - b.b⁻¹)) => have q96 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q95 (@Cash.Proof.negLE ℝ _ q2 _ q1) :); have q97 := (Cash.Proof.hadd _ _ _ _ _ q84 (Cash.L.unpackD _ _
                        (Cash.L.packD _ _ q96)) (@Cash.Proof.right0 ℝ _ _ _ q63 _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q92 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q98 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q61 q97
                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q13 _ _ q6 _ _ _ q93 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                        (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q98 :)
                      exact Classical.byContradiction q99))

set_option maxHeartbeats 4000000 in
theorem price : 0 < t.p ∧ t.p ≤ 2 ∧ t.p ≤ 2*t.b.ell ∧ t.b.ell ≤ 2*t.p := by
  have e : t.b.ell ≤ 1 := by
    unfold Band.ell; (set_option backward.isDefEq.respectTransparency false in
                      let q2 := t.b.b
                      let q3 := t.b.a
                      let q4 := log (q2 / q3)
                      let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q6 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)
                      have q7 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                      have q8 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q9 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) q8 rfl
                      have q10 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q11 := Cash.Proof.mLeaf _ _ _ (⟨204374, 0, 0⟩) (⟨1, 0, 0⟩) (⟨204374, 0, 0⟩) q10 rfl
                      have q12 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000, 0⟩) (⟨50000, 0, 0⟩) rfl
                      have q13 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨204374, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q14 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.hpos ℝ q5 (⟨17, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q9 q11 (Cash.Proof.left0 _ _ _ _ _ q12 q13) (@Eq.refl Bool true)
                      have q15 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨204374, 0, 0⟩) (⟨0, 204374, 0⟩) rfl
                      have q16 := Cash.Proof.both _ _ _ _ _ _ _ q12 q15 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q17 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q18 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 49999⟩) (⟨1, 0, 0⟩) q17 rfl
                      have q19 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 204374, 0⟩) (⟨1, 0, 49999⟩) (⟨0, 102187, 24999⟩) q19 rfl
                      have q21 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.aj ℝ _ _ _)
                      have q22 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 49999⟩) rfl) q21 (Cash.L.negD _ _ 1 q16 (Cash.L.packD _ _ q14))
                      have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q24 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 102187, 24999⟩) (⟨102187, 0, 24999⟩) rfl
                      have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q26 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨102187, 0, 24999⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q25 q22)
                      have q27 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                      have q28 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q29 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                      have q30 := Cash.L.log2Upper _ _ q7 (Cash.Proof.left1 _ _ _ _ _ q28 q29)
                      have q31 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q19 rfl
                      have q33 := Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj ℝ _ _ _)
                      have q34 := Cash.L.posScaleD _ _ _ 1 q27 q33 (Cash.L.packD _ _ q30)
                      have q35 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q34
                      have q36 := @Cash.Proof.hpos ℝ q5 (⟨3388883490709486884731209, 0, 104166249999999999⟩) rfl
                      have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3388883490709486884731209, 0, 104166249999999999⟩) (⟨3388883490709486884731209, 0, 104166249999999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨3388883490709486884731209, 0, 104166249999999999⟩) (⟨0, 48891253396114711, 1041662499⟩) q19 rfl
                      have q39 := Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@Cash.Proof.aj ℝ _ _ _)
                      let q40 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                      have q41 := @Cash.Proof.cLeaf ℝ q5 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q41
                      let q43 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
                      have q44 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹)) q44
                      let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                      have q47 := @Cash.Proof.ajs ℝ q5 q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                      have q48 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q42 q45 q47) (And.right (And.right (Cash.L.Rules.inv q3)))
                      have q49 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q50 := @Cash.Proof.cLeaf ℝ q5 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                      let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                      have q54 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q52 q53) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q51 (Cash.L.packD _ _ q48))
                      have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q43) rfl
                      have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q40) rfl
                      have q57 := Cash.Proof.mulL _ _ _ _ _ _ q55 q56 (@Cash.Proof.aj ℝ _ _ q46)
                      let q59 := Cash.Proof.pre q3 1 Cash.Proof.eps
                      let q60 := Cash.Proof.leaf ⟨17, 0, 9⟩ q59
                      let q61 := Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps
                      let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                      let q63 := Cash.Proof.pre q2 1 Cash.Proof.eps
                      let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                      let q65 := Cash.Proof.pre (Cash.L.Lg q64) 1 Cash.Proof.eps
                      let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
                      let q67 := Cash.Proof.node q62 q66
                      have q69 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
                        (@Cash.Proof.azr ℝ _ _)) (Band.pos t.b)
                      have q70 := @Cash.Proof.cLeaf ℝ q5 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q70
                      have q72 := @Cash.Proof.ajs ℝ q5 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
                      have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q71 q72
                      have q74 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73 (Band.lt t.b)
                      have q75 := @Cash.Proof.cLeaf ℝ q5 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q76 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q77 := Cash.Proof.both _ _ _ _ _ _ _ q75 q76 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q78 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q79 := Cash.Proof.both _ _ _ _ _ _ _ q70 q78 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q80 := Cash.L.negD _ _ 2 q79 (Cash.L.negD _ _ 1 q77 (Cash.L.packD _ _ q74))
                      have q81 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))
                      have q82 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) q64 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) Cash.Proof.z q64 q75 (@Cash.Proof.azl ℝ q5 q64)
                      let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
                      have q84 := Cash.Proof.left1 _ _ _ _ _ q50 (@Cash.Proof.azr ℝ q5 q83)
                      have q86 := fun (q68 : Cash.L.D q64 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q64) q81 q82 q84 _ 1 1 _ q68 (Cash.L.packD _ _ q69) q80 (@Cash.L.topD ℝ q5
                        (Cash.Proof.node q83 q46)) (@Eq.refl Bool true)
                      have q87 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 15)
                      have q88 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have q89 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q90 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 10) q89
                      have q91 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 0⟩) (⟨1, 0, 9⟩) (⟨17, 0, 9⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q92 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 17) q90 q91
                      have q93 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 9⟩) (⟨1, 0, 0⟩) (⟨17, 0, 9⟩) (@Cash.Proof.epsL ℝ q5 q59) rfl
                      have q94 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 17 10) q92) (@Cash.Proof.normAtom ℝ q5 q3) q93
                      have q95 := Cash.Proof.normSub _ _ _ _ _ q94 (@Cash.Proof.normNeg ℝ _ q2 q64 _ (@Cash.Proof.normAtom ℝ q5 q2) q76) (@Cash.Proof.aj ℝ _ q60 _)
                      have q96 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q95 (And.right (And.right (And.right (span t))))
                      have q97 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 9⟩) (⟨10, 0, 16⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q59) rfl
                      have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 16⟩) (⟨0, 10, 16⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                      have q99 := Cash.Proof.mulL _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj ℝ _ _ _)
                      have q100 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 16⟩) rfl) q99 (Cash.L.packD _ _ q96)
                      have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17, 0, 9⟩) (⟨17, 0, 9⟩) (@Cash.Proof.epsR ℝ q5 q59) rfl
                      have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 16⟩) (⟨17, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                      have q103 := Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@Cash.Proof.aj ℝ _ q60 _)
                      have q104 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨17, 0, 9⟩) rfl) q103 q100
                      have q105 := @Cash.Proof.left1 ℝ _ q60 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) q64 Cash.Proof.z q60 q78 (@Cash.Proof.azr ℝ q5 q60)
                      have q106 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q107 := @Cash.Proof.left1 ℝ _ q62 q66 q83 Cash.Proof.z q62 q106 (@Cash.Proof.azr ℝ q5 q62)
                      have q108 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨17, 0, 9⟩) rfl) q101 (@Cash.L.topD ℝ _ _)
                      have q110 := fun (q58 : Cash.L.D q67 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q60) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q64) q105 q107 _ _ _ _ q108
                        (Cash.L.refute _ _ q86) q104 q58 (@Eq.refl Bool true)
                      have q111 := @Cash.L.unpackD ℝ q5 q67 Cash.Proof.Kind.ge (Cash.L.refute _ _ q110)
                      have q112 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q54 q57) q111 (@Cash.Proof.left0 ℝ _ _ q46 q67 _ _ (@Cash.Proof.aj ℝ _ _ q67) (@Cash.Proof.aj ℝ _ _ q46))
                      let q114 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q61)) (Cash.Proof.node
                        (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q53)
                      have q115 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 9⟩) (⟨10, 0, 0⟩) (⟨17, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q116 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                      have q117 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q118 := Cash.L.assemble _ _ _ _ _ _ q7 q116 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q117 (@Cash.Proof.aj ℝ _ _ _)
                      have q119 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q120 := Cash.Proof.both _ _ _ _ _ _ _ q28 q119 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q121 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q122 := Cash.L.ratio _ _ _ _ _ _ q6 q118 (@Cash.Proof.hpos ℝ q5 (⟨17, 0, 9⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) q115 (Cash.Proof.left1 _ _ _ _ _ q120 q121)
                      have q123 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q124 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q62 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                        (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q62 q123 (@Cash.Proof.azl ℝ q5 q62)
                      have q125 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q126 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q127 := Cash.Proof.both _ _ _ _ _ _ _ q125 q126 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q128 := Cash.Proof.both _ _ _ _ _ _ _ q127 q50 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q129 := Cash.Proof.both _ _ _ _ _ _ _ q124 q128 (@Cash.Proof.azr ℝ q5 q62)
                      have q130 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q122 q81 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q60) q93 (@Cash.Proof.left1 ℝ _ _ _ q53 _ _ (@Cash.Proof.aj ℝ _ _ q53) (@Cash.Proof.aj ℝ _ _ _)) q129
                      have q131 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q132 := Cash.Proof.both _ _ _ _ _ _ _ q23 q131 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q133 := Cash.Proof.both _ _ _ _ _ _ _ q120 q41 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q134 := Cash.Proof.both _ _ _ _ _ _ _ q132 q133 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q136 := fun (q113 : Cash.L.D q114 3) => Cash.L.orClash _ _ _ _ q130 (@Cash.L.posScaleD ℝ _ _ q60 _ 3 (@Cash.Proof.hpos ℝ q5 (⟨17, 0, 9⟩) rfl) q101 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true)
                        (Cash.L.packD _ _ q69))) (Cash.L.negD _ _ _ q134 q113)
                      have q137 := @Cash.L.unpackD ℝ q5 q114 Cash.Proof.Kind.eq (Cash.L.refute _ _ q136)
                      let q139 := Cash.Proof.pre q4 1 Cash.Proof.eps
                      let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q139
                      let q141 := Cash.Proof.node (Cash.Proof.node q52 q83) q140
                      have q142 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)
                      have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q142) rfl
                      have q144 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q143
                      have q145 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 q3) q144) (@Cash.Proof.normAtom ℝ q5 q4)
                      have q146 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q64) (@Cash.L.linkGiven ℝ _ _ _ _ q52 (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ q5 q3)
                        (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹))) q145 q143 (@Cash.Proof.ajs ℝ q5 q83 q52) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                        (@Cash.Proof.both ℝ _ _ q66 q52 q83 _ _ _ q49 q106 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _))
                      let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q139
                      have q150 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q151 := Cash.Proof.left0 _ _ _ _ _ q150 (@Cash.Proof.azl ℝ q5 q149)
                      have q152 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                      have q153 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q154 := @Cash.Proof.cLeaf ℝ q5 q139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q155 := Cash.Proof.both _ _ _ _ _ _ _ q153 q154 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q156 := @Cash.Proof.cLeaf ℝ q5 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q157 := Cash.Proof.both _ _ _ _ _ _ _ q150 q156 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q158 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q153
                      have q159 := @Cash.Proof.ajs ℝ q5 q149 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                      have q160 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q158 q159
                      let q162 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q149
                      let q163 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q140
                      have q169 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q170 := Cash.Proof.both _ _ _ _ _ _ _ q44 q169 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q171 := Cash.Proof.both _ _ _ _ _ _ _ q170 q154 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q176 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q177 := Cash.Proof.both _ _ _ _ _ _ _ q176 q106 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q178 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q49 q121) q177 q121
                      have q179 := @Cash.Proof.right0 ℝ _ q53 q140 q46 Cash.Proof.z q140 q50 (@Cash.Proof.azl ℝ q5 q140)
                      have q180 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                        (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q140
                      have q181 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q140)
                      have q182 := Cash.Proof.both _ _ _ _ _ _ _ q178 (Cash.Proof.right1 _ _ _ _ _ q179 q180) q181
                      have q184 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨3388883490709486884731209, 0, 104166249999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q185 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 48891253396114711, 1041662499⟩) (⟨0, 1, 0⟩) (⟨0, 48891254437777211, 1041662499⟩) rfl
                      have q186 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 48891254437777211, 1041662499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                        (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q187 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 48891254437777211, 1041662499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q140
                      have q188 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q185 q186) q187
                      have q189 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨3388883490709486884731209, 0, 104166249999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 48891254437777211, 1041662499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q140)
                      have q191 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                      have q192 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                      have q193 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q194 := Cash.L.log2Lower _ _ q7 (Cash.Proof.left0 _ _ _ _ _ q192 q193)
                      have q195 := Cash.Proof.both _ _ _ _ _ _ _ q192 q125 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q196 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q197 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q19 rfl
                      have q198 := Cash.Proof.mulL _ _ _ _ _ _ q196 q197 (@Cash.Proof.aj ℝ _ _ _)
                      have q199 := Cash.L.posScaleD _ _ _ 2 q191 q198 (Cash.L.negD _ _ 1 q195 (Cash.L.packD _ _ q194))
                      have q200 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                      have q201 := Cash.Proof.both _ _ _ _ _ _ _ q153 q200 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q202 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q201 q199)
                      have q203 := @Cash.Proof.hpos ℝ q5 (⟨3388883386543236884731209, 0, 104166249999999999⟩) rfl
                      have q204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3388883386543236884731209, 0, 104166249999999999⟩) (⟨0, 3388883386543236884731209, 104166249999999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q205 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨3388883386543236884731209, 0, 104166249999999999⟩) (⟨97782505197330151, 0, 2083324999⟩) q19 rfl
                      have q206 := Cash.Proof.mulL _ _ _ _ _ _ q204 q205 (@Cash.Proof.aj ℝ _ _ _)
                      have q207 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q10 rfl
                      have q208 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q209 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q208 rfl
                      have q210 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                      have q211 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q212 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q7 q116 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q207 q209 (Cash.Proof.left0 _ _ _ _ _ q210 q211) (@Eq.refl Bool true)
                      have q213 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 0⟩) (⟨0, 83333, 0⟩) rfl
                      have q214 := Cash.Proof.both _ _ _ _ _ _ _ q210 q213 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q215 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) q19 rfl
                      have q216 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) q216 rfl
                      have q218 := Cash.Proof.mulL _ _ _ _ _ _ q215 q217 (@Cash.Proof.aj ℝ _ _ _)
                      have q219 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 193492⟩) rfl) q218 (Cash.L.negD _ _ 1 q214 (Cash.L.packD _ _ q212))
                      have q220 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 193492⟩) (⟨83333, 0, 193492⟩) rfl
                      have q221 := Cash.Proof.both _ _ _ _ _ _ _ q125 q220 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q222 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193492⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q221 q219)
                      have q223 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨193493, 0, 83332⟩) (⟨0, 193493, 83332⟩) q19 rfl
                      have q224 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨193493, 0, 83332⟩) (⟨1, 0, 0⟩) q216 rfl
                      have q225 := Cash.Proof.mulL _ _ _ _ _ _ q223 q224 (@Cash.Proof.aj ℝ _ _ _)
                      have q226 := Cash.Proof.hmul _ _ _ _ _ q222 (@Cash.Proof.hpos ℝ q5 (⟨193493, 0, 83332⟩) rfl) q225
                      have q227 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨97782505197330151, 0, 2083324999⟩) (⟨0, 193493, 83332⟩)
                        (⟨97782500360005151, 0, 2083324999⟩) rfl
                      have q228 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨97782500360005151, 0, 2083324999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                        (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q229 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 3388883386543236884731209, 104166249999999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨97782500360005151, 0, 2083324999⟩ (Cash.Proof.pre (Cash.L.Lg
                        (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                      have q230 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q227 q228) q229
                      have q231 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q202 q203 q206) q226 q230
                      have q233 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 3388883386543236884731209, 104166249999999999⟩) (⟨0, 1, 0⟩) (⟨0, 3388883490709486884731209, 104166249999999999⟩) rfl
                      have q234 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨97782500360005151, 0, 2083324999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q149
                      have q235 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 3388883490709486884731209, 104166249999999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨97782500360005151, 0, 2083324999⟩ (Cash.Proof.pre
                        (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q149)
                      have q237 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨3388883490709486884731209, 0, 104166249999999999⟩) (⟨0, 3388883490709486884731209, 104166249999999999⟩) rfl
                      have q238 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q239 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 48891254437777211, 1041662499⟩) (⟨97782500360005151, 0, 2083324999⟩)
                        (⟨0, 102187, 24999⟩) rfl
                      have q240 := Cash.Proof.both _ _ _ _ _ _ _ q239 q119 (@Cash.Proof.azr ℝ _ _)
                      have q241 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 102187, 24999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q242 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 102187, 24999⟩ (Cash.Proof.pre (Cash.L.Lg
                        (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q243 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q237 q238) (Cash.Proof.both _ _ _ _ _ _ _ q240 q154 q241) q242
                      have q246 := fun (q1 : ¬q4 ≤ 1) => have q161 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q160 (Cash.Proof.negLE _ _ _ q1) :); have q164 := (@Cash.L.negD ℝ _ q162 q163 1 q157 (Cash.L.packD _ _ q161) :);
                        have q166 := (fun (q148 : Cash.L.D q149 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q149) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q151
                        (@Cash.Proof.azr ℝ _ _) _ 1 1 _ q148 q152 (@Cash.L.negD ℝ _ q163 q162 2 q155 q164) (@Cash.L.topD ℝ _ _) rfl :); have q167 := (@Cash.L.weaken ℝ _ q149 1 3 rfl (Cash.L.refute _ _ q166) :); have q168 := (fun
                        (q147 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps))) 4) => Cash.L.atZero _ _ q145 q147 q167 :); have q173 := (fun (q138 : Cash.L.D q141 3) =>
                        Cash.L.orClash _ _ _ _ q146 (Cash.L.refute _ _ q168) (Cash.L.negD _ _ _ q171 q138) :); have q174 := (@Cash.L.unpackD ℝ q5 q141 Cash.Proof.Kind.eq (Cash.L.refute _ _ q173) :);
                        have q175 := (Cash.Proof.hadd _ _ _ _ _ q137 q174 (@Cash.Proof.both ℝ _ _ _ _ q140 _ _ _ (@Cash.Proof.both ℝ _ _ _ q52 q83 _ _ _ (@Cash.Proof.aj ℝ _ _ q52) (@Cash.Proof.aj ℝ _ _ q83) (@Cash.Proof.aj ℝ _ _ _))
                        (@Cash.Proof.left1 ℝ _ _ q53 q140 _ _ (@Cash.Proof.aj ℝ _ q53 q140) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q183 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q112 q175 q182 :);
                        have q190 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q35 q36 q39) q183 (Cash.Proof.both _ _ _ _ _ _ _ q184 q188 q189) :);
                        have q232 := (@Cash.L.unpackD ℝ q5 q162 Cash.Proof.Kind.gt (@Cash.L.negD ℝ _ q163 q162 2 q155 q164) :); have q236 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q231 q232
                        (Cash.Proof.both _ _ _ _ _ _ _ q233 q234 q235) :); have q244 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q190 q236 q243 :); have q245 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q244
                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q123 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q245 :)
                      exact Classical.byContradiction q246)
  unfold Wing.p
  refine ⟨by (set_option backward.isDefEq.respectTransparency false in
              let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
              have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
              have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.a 1 Cash.Proof.eps))
              have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.a) q3 q4
              have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (And.left (span t))
              have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q3 (@Cash.Proof.azr ℝ _ _)) (Band.mu_pos t.b)
              have q8 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Band.mu t.b) 1 Cash.Proof.eps)
              have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t.a _ _ _ 1 q8) rfl
              have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.a) (@Cash.Proof.normAtom ℝ q2 (Band.mu t.b)) q9
              have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t.a 1 (Cash.Proof.pre (Band.mu t.b) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q10 q11) (@Cash.Proof.azl ℝ _ _)
              have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t.a 1 (Cash.Proof.pre (Band.mu t.b) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              have q16 := fun (q1 : ¬0 < t.a * Band.mu t.b) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :);
                (Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 1 1 6 (Cash.L.packD _ _ q6) (Cash.L.packD _ _ q7) (Cash.L.negD _ _ 5 q14
                   (Cash.L.packD _ _ q13)) rfl :)
              exact Classical.byContradiction q16),?_,?_,?_⟩ <;>
    (first
     | (set_option backward.isDefEq.respectTransparency false in
        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
        let q5 := Cash.Proof.pre t.a 1 Cash.Proof.eps
        let q6 := Cash.Proof.leaf ⟨1, 0, 1⟩ q5
        let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
        let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
        let q9 := Cash.Proof.pre t.b.a 1 Cash.Proof.eps
        let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
        let q11 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
        let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
        have q13 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
        have q14 := @Cash.Proof.left1 ℝ _ q10 (Cash.Proof.leaf ⟨0, 1, 1⟩ q5) q6 Cash.Proof.z q10 q13 (@Cash.Proof.azr ℝ q4 q10)
        have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
        have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
        let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
        have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t.a) q16 (@Cash.Proof.azr ℝ q4 q17)
        have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (And.left (span t))
        have q20 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q15 (Cash.L.packD _ _ q19)
        have q21 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
        have q22 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q21
        have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t.a) q22 q15
        have q24 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
        have q25 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 t.a 2) q23) q24
        have q26 := @Cash.Proof.aj ℝ q4 q10 (Cash.Proof.leaf ⟨0, 1, 1⟩ q5)
        have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t.b.a) q25 q26
        have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (And.left (And.right (span t)))
        have q29 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
        have q31 := Cash.Proof.left0 _ _ _ _ _ q29 (@Cash.Proof.azl ℝ q4 q30)
        have q32 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q33 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
        have q36 := fun (q3 : Cash.L.D (Cash.Proof.node q8 q12) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q10) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q14 q31 _ _ 5 2
          (@Cash.L.topD ℝ q4 q10) q20 (Cash.L.packD _ _ q28) (Cash.L.negD _ _ _ q34 q3) (@Eq.refl Bool true)
        have q37 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q30) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q34 (Cash.L.refute _ _ q36))
        let q39 := Cash.Proof.pre (Band.mu t.b) 1 Cash.Proof.eps
        let q40 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q39)) 1 Cash.Proof.eps
        let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
        let q42 := Cash.Proof.pre t.a 1 q39
        let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
        let q44 := Cash.Proof.pre (Cash.L.Lg q43) 1 Cash.Proof.eps
        let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
        let q46 := Cash.Proof.pre (Cash.L.Lg q17) 1 Cash.Proof.eps
        let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
        let q48 := Cash.Proof.node q41 (Cash.Proof.node q45 q47)
        have q49 := Cash.Proof.preL t.a _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q39)
        have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
        have q51 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q39)
        have q52 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q53 := @Cash.Proof.cLeaf ℝ q4 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
        have q55 := Cash.Proof.left1 _ _ _ _ _ q53 (@Cash.Proof.azr ℝ q4 q54)
        have q56 := Cash.Proof.both _ _ _ _ _ _ _ q52 q55 (@Cash.Proof.azl ℝ q4 q54)
        have q57 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q17) q51 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q43) q50 (@Cash.Proof.ajs ℝ q4 q47 q41) q56
        have q59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q16 (@Cash.Proof.azr ℝ _ _)) (Band.mu_pos t.b)
        have q61 := fun (q58 : Cash.L.D q43 6) => Cash.L.Product.conflict _ _ _ q50 1 1 _ (Cash.L.packD _ _ q19) (Cash.L.packD _ _ q59) q58 rfl
        have q62 := @Cash.L.weaken ℝ _ q43 1 3 rfl (Cash.L.refute _ _ q61)
        have q63 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q64 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q65 := @Cash.Proof.cLeaf ℝ q4 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q66 := Cash.Proof.both _ _ _ _ _ _ _ q64 q65 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
        have q67 := Cash.Proof.both _ _ _ _ _ _ _ q63 q66 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
        have q69 := fun (q38 : Cash.L.D q48 3) => Cash.L.orClash _ _ _ _ q57 q62 (Cash.L.negD _ _ _ q67 q38)
        have q70 := @Cash.L.unpackD ℝ q4 q48 Cash.Proof.Kind.eq (Cash.L.refute _ _ q69)
        let q72 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
        have q73 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
        have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
        have q75 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q76 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q73 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q74 q75
        have q77 := @Cash.Proof.ajs ℝ q4 q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
        have q78 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q79 := Cash.Proof.left0 _ _ _ _ _ q78 (@Cash.Proof.azl ℝ q4 q8)
        have q80 := Cash.Proof.both _ _ _ _ _ _ _ q79 q53 (@Cash.Proof.azr ℝ q4 q8)
        have q81 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q17) q76 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q15 q77 q80
        have q82 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q15 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q19))
        have q83 := fun (q71 : Cash.L.D q72 3) => Cash.L.orClash _ _ _ _ q81 q82 q71
        have q84 := @Cash.L.unpackD ℝ q4 q72 Cash.Proof.Kind.eq (Cash.L.refute _ _ q83)
        have q85 := Cash.Proof.hadd _ _ _ _ _ q70 q84 (@Cash.Proof.both ℝ _ q41 _ _ _ _ q45 _ (@Cash.Proof.right0 ℝ _ _ q8 q41 _ _ (@Cash.Proof.aj ℝ _ q41 _) (@Cash.Proof.aj ℝ _ _ q8)) (@Cash.Proof.left1 ℝ _ q45 q47 _ _ q45 q65
          (@Cash.Proof.azr ℝ _ q45)) (@Cash.Proof.aj ℝ _ _ q45))
        have q87 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
        have q88 := Cash.Proof.left0 _ _ _ _ _ q87 (@Cash.Proof.azl ℝ q4 q43)
        have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
        have q90 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
        have q91 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q89 q90
        have q92 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
        have q93 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q92
        have q94 := @Cash.Proof.ajs ℝ q4 q43 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
        have q95 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ q17 _ q43 (@Cash.Proof.normAtom ℝ q4 t.a) (@Cash.Proof.normAtom ℝ _ _) q50) q93 q94
        have q97 := @Cash.Proof.cLeaf ℝ q4 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q98 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q43 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q42) Cash.Proof.z Cash.Proof.z Cash.Proof.z q87 q97
          (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
        have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q42) (@Eq.refl Bool true)
        let q100 := Cash.Proof.leaf ⟨0, 1, 1⟩ q42
        have q101 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q100
        have q103 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q104 := @Cash.Proof.cLeaf ℝ q4 q42 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
        let q105 := Cash.Proof.leaf ⟨1, 0, 1⟩ q42
        have q106 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q100 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q105 Cash.Proof.z Cash.Proof.z Cash.Proof.z q103 q104 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
        have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
        have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q42) rfl
        have q109 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q43
        have q110 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q105 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q43 (Cash.Proof.node (Cash.Proof.leaf
          ⟨0, 2, 0⟩ Cash.Proof.eps) q43) q107 q108 q109
        let q117 := Cash.Proof.pre (Band.ell t.b) 1 Cash.Proof.eps
        let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q117
        let q119 := Cash.Proof.pre (Cash.L.Lg q118) 1 Cash.Proof.eps
        let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ q119
        have q121 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q122 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q118 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q118 q121 (@Cash.Proof.azl ℝ q4 q118)
        have q123 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Band.ell t.b)) q16 (@Cash.Proof.azr ℝ q4 q118)
        have q124 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q123 (Band.ell_pos t.b)
        have q125 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
        have q126 := @Cash.Proof.cLeaf ℝ q4 q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q127 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Band.ell t.b)) q126
        have q128 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q117)
        have q129 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q127 q128
        have q130 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q129 e
        have q131 := @Cash.Proof.cLeaf ℝ q4 q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q132 := Cash.Proof.both _ _ _ _ _ _ _ q103 q131 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
        have q134 := fun (q116 : Cash.L.D q120 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q118) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q122 (@Cash.Proof.azr ℝ q4 q120) 1 _ 6 _
          (@Cash.L.packD ℝ _ q118 Cash.Proof.Kind.gt q124) q125 (Cash.L.negD _ _ 5 q132 (Cash.L.packD _ _ q130)) q116 (@Eq.refl Bool true)
        have q135 := @Cash.Proof.cLeaf ℝ q4 q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        let q136 := Cash.Proof.leaf ⟨0, 1, 0⟩ q119
        have q137 := @Cash.L.unpackD ℝ q4 q136 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q135 (Cash.L.refute _ _ q134))
        let q140 := Cash.Proof.pre (Band.mu t.b) 1 q9
        let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q140
        let q142 := Cash.Proof.pre (Cash.L.Lg q141) 1 Cash.Proof.eps
        let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ q142
        let q144 := Cash.Proof.node q41 (Cash.Proof.node q143 q30)
        have q145 := Cash.Proof.preR (Band.mu t.b) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q9)
        have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
        have q147 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q10) q51 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q141) q146 (@Cash.Proof.ajs ℝ q4 q30 q41) (@Cash.Proof.both ℝ _ _ _ q41 q30 _ _ _ q52
          (@Cash.Proof.left1 ℝ _ _ q12 q30 _ _ q33 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
        have q149 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t.b.a) q16 (@Cash.Proof.azr ℝ q4 q10)
        have q150 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q149 (Band.pos t.b)
        have q152 := fun (q148 : Cash.L.D q141 6) => Cash.L.Product.conflict _ _ _ q146 1 1 _ (@Cash.L.packD ℝ _ q10 Cash.Proof.Kind.gt q150) (Cash.L.packD _ _ q59) q148 (@Eq.refl Bool true)
        have q153 := @Cash.L.weaken ℝ _ q141 1 3 rfl (Cash.L.refute _ _ q152)
        have q154 := @Cash.Proof.cLeaf ℝ q4 q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q155 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q156 := Cash.Proof.both _ _ _ _ _ _ _ q154 q155 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
        have q157 := Cash.Proof.both _ _ _ _ _ _ _ q63 q156 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
        have q159 := fun (q139 : Cash.L.D q144 3) => Cash.L.orClash _ _ _ _ q147 q153 (Cash.L.negD _ _ _ q157 q139)
        have q160 := @Cash.L.unpackD ℝ q4 q144 Cash.Proof.Kind.eq (Cash.L.refute _ _ q159)
        have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q40) (@Eq.refl Bool true)
        have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q142) rfl
        have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
        have q164 := Cash.Proof.mulL _ _ _ _ _ _ q162 q163 (@Cash.Proof.aj ℝ _ _ q12)
        let q165 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
        let q166 := Cash.Proof.leaf ⟨1, 0, 0⟩ q142
        have q167 := @Cash.Proof.aj ℝ q4 q165 (Cash.Proof.node q166 q12)
        have q168 := Cash.Proof.heqMul _ _ _ q160 (Cash.Proof.mulL _ _ _ _ _ _ q161 q164 q167)
        have q169 := @Cash.Proof.cLeaf ℝ q4 q142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q170 := @Cash.Proof.cLeaf ℝ q4 q119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q171 := Cash.Proof.both _ _ _ _ _ _ _ q169 q170 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
        let q173 := Cash.Proof.node q166 q136
        have q174 := Cash.Proof.left0 _ _ _ _ _ q154 (@Cash.Proof.azl ℝ q4 q120)
        have q175 := @Cash.Proof.cLeaf ℝ q4 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q176 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t.b.a) (@Cash.Proof.normAtom ℝ q4 (Band.mu t.b)) q146
        let q177 := Cash.Proof.leaf ⟨0, 1, 0⟩ q140
        have q178 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Band.ell t.b)) (Cash.Proof.normNeg _ _ _ q176 q175) (@Cash.Proof.ajs ℝ q4 q118 q177)
        have q179 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q178 (And.left (band_ell t.b))
        have q180 := @Cash.Proof.cLeaf ℝ q4 q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q181 := @Cash.Proof.both ℝ _ q177 q118 q141 (Cash.Proof.leaf ⟨0, 1, 0⟩ q117) Cash.Proof.z Cash.Proof.z Cash.Proof.z q180 q126 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
        have q182 := Cash.Proof.both _ _ _ _ _ _ _ q175 q131 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
        have q183 := Cash.L.negD _ _ 6 q182 (Cash.L.negD _ _ 5 q181 (Cash.L.packD _ _ q179))
        have q184 := Cash.Proof.left0 _ _ _ _ _ q180 (@Cash.Proof.azl ℝ q4 q118)
        let q185 := Cash.Proof.node q143 q120
        have q187 := fun (q172 : Cash.L.D q173 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q118) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q141) q184 q174 _ _ 5 2 (@Cash.L.topD ℝ q4 q118)
          (Cash.L.refute _ _ q152) q183 (@Cash.L.negD ℝ _ q173 q185 1 q171 q172) (@Eq.refl Bool true)
        have q188 := @Cash.L.negD ℝ _ q173 q185 6 q171 (Cash.L.refute _ _ q187)
        have q189 := @Cash.L.unpackD ℝ q4 q185 Cash.Proof.Kind.ge q188
        have q190 := Cash.Proof.hadd _ _ _ _ _ q168 q189 (@Cash.Proof.left1 ℝ _ q165 _ q185 _ _ (@Cash.Proof.left0 ℝ _ q166 q12 q185 q120 _ (@Cash.Proof.right0 ℝ _ q143 q120 q166 _ q120 q169 (@Cash.Proof.azl ℝ q4 q120))
          (@Cash.Proof.aj ℝ _ q120 q12)) (@Cash.Proof.aj ℝ _ q165 _))
        have q191 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q165
        have q192 := @Cash.Proof.right0 ℝ _ q120 q12 q136 Cash.Proof.z q12 q170 (@Cash.Proof.azl ℝ q4 q12)
        let q193 := Cash.Proof.node q54 q12
        have q194 := @Cash.Proof.left1 ℝ _ q54 q136 (Cash.Proof.node q120 q12) q12 q193 q192 (@Cash.Proof.aj ℝ q4 q54 q12)
        have q195 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q165 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q193
        have q199 := fun (q1 : ¬t.a * Band.mu t.b ≤ 2) => have q96 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q95 (Cash.Proof.negLE _ _ _ q1) :); have q102 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl)
          (Cash.Proof.mulL _ _ _ _ _ _ q21 q99 q101) (Cash.L.negD _ _ 1 q98 (Cash.L.packD _ _ q96)) :); have q111 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q110 (Cash.L.negD _ _ _ q106 q102) :); have q113 := (fun
          (q86 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q45) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
          (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q43) q73 q88 (@Cash.Proof.left0 ℝ _ _ q54 _ _ q54 q75 (@Cash.Proof.azl ℝ q4 q54)) _ _ _ 6 (@Cash.L.topD ℝ q4 q43) q91 q111 (@Cash.L.negD ℝ _ _ _ 5
          (@Cash.Proof.both ℝ _ _ q45 _ q54 _ _ _ q78 q64 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q86) rfl :); have q114 := (Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ _ q45 _ q54 _ _ _ q78 q64 (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
          (Cash.L.refute _ _ q113) :); have q115 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q54) Cash.Proof.Kind.gt q114 :);
          have q138 := (Cash.Proof.hadd _ _ _ _ _ q115 q137 (@Cash.Proof.left1 ℝ _ _ q54 q136 _ _ (@Cash.Proof.aj ℝ _ q54 q136) (@Cash.Proof.aj ℝ _ _ _)) :);
          have q196 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q138 q190 (Cash.Proof.both _ _ _ _ _ _ _ q191 q194 q195) :); have q197 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q85 q196
          (@Cash.Proof.both ℝ _ _ q45 _ q193 q8 q12 _ (@Cash.Proof.left0 ℝ _ _ q8 _ _ q8 (@Cash.Proof.both ℝ _ q41 _ q165 _ _ _ _ q63 q78 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 q8))
          (@Cash.Proof.right0 ℝ _ q54 q12 q45 _ q12 q64 (@Cash.Proof.azl ℝ q4 q12)) (@Cash.Proof.aj ℝ _ q8 q12)) :); have q198 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q197 (@Cash.Proof.both ℝ _ _ q30 q8 q12 _ _ _ q29 q155
          (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q198 :)
        exact Classical.byContradiction q199)
     | (set_option backward.isDefEq.respectTransparency false in
        let q2 := Band.mu t.b
        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
        let q6 := Cash.Proof.pre t.b.a 1 Cash.Proof.eps
        let q7 := Cash.Proof.pre q2 1 q6
        let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
        let q9 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
        let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
        let q11 := Cash.Proof.pre (Band.ell t.b) 1 Cash.Proof.eps
        let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
        let q13 := Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps
        let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
        let q15 := Cash.Proof.node q10 q14
        have q17 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q6)
        have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
        have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
          (Band.pos t.b)
        have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
          (Band.mu_pos t.b)
        have q22 := fun (q16 : Cash.L.D q8 6) => Cash.L.Product.conflict _ _ _ q18 1 1 _ (Cash.L.packD _ _ q19) (Cash.L.packD _ _ q20) q16 rfl
        have q23 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
        let q25 := Cash.Proof.pre q2 1 Cash.Proof.eps
        let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
        have q27 := @Cash.Proof.normMul ℝ _ t.b.a q2 q24 q26 q8 (@Cash.Proof.normAtom ℝ q5 t.b.a) (@Cash.Proof.normAtom ℝ q5 q2) q18
        let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
        have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Band.ell t.b)) (Cash.Proof.normNeg _ _ _ q27 q23) (@Cash.Proof.ajs ℝ q5 q12 q28)
        have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 (And.left (band_ell t.b))
        have q31 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q32 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q33 := @Cash.Proof.both ℝ _ q28 q12 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) Cash.Proof.z Cash.Proof.z Cash.Proof.z q31 q32 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q35 := fun (q4 : Cash.L.D q15 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q12) (@Cash.Proof.left1 ℝ _ q8 _ q12 _ q8
          (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@Cash.Proof.azr ℝ _ q8)) (@Cash.Proof.left1 ℝ _ q10 q14 _ _ q10 (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) (@Cash.Proof.azr ℝ _ q10)) _ _ 6 _ (Cash.L.refute _ _ q22) (@Cash.L.topD ℝ q5 q12)
          (Cash.L.negD _ _ 5 q33 (Cash.L.packD _ _ q30)) q4 rfl
        have q36 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q37 := @Cash.Proof.cLeaf ℝ q5 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
        let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
        have q41 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q39 q40) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q38 (Cash.L.refute _ _ q35))
        let q43 := Cash.Proof.pre (Cash.L.Lg q24) 1 Cash.Proof.eps
        let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
        let q45 := Cash.Proof.pre t.a 1 Cash.Proof.eps
        let q46 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q45)) 1 Cash.Proof.eps
        let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
        let q48 := Cash.Proof.node q44 q47
        have q49 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 1⟩ q45)
        have q50 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
        have q51 := Cash.Proof.left0 _ _ _ _ _ q50 (@Cash.Proof.azl ℝ q5 q24)
        have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q45) rfl
        have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
        have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t.a) q53 (@Cash.Proof.azr ℝ q5 q54)
        have q56 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q55 (And.left (span t))
        have q57 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q52 (Cash.L.packD _ _ q56)
        have q58 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
        have q59 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q58
        have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t.a) q59 q52
        have q61 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
        have q62 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 t.a 2) q60) q61
        have q63 := @Cash.Proof.ajs ℝ q5 q24 (Cash.Proof.leaf ⟨0, 1, 1⟩ q45)
        have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t.b.a) q62 q63
        have q65 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q64 (And.left (And.right (span t)))
        have q66 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q67 := Cash.Proof.both _ _ _ _ _ _ _ q50 q66 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q45) rfl
        have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
        have q70 := Cash.Proof.mulL _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj ℝ _ q54 _)
        have q71 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q70 (Cash.L.negD _ _ 5 q67 (Cash.L.packD _ _ q65))
        have q72 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q73 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
        have q74 := Cash.Proof.both _ _ _ _ _ _ _ q72 q73 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q45) rfl
        have q76 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
        have q77 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ q45) q24
        have q78 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q75 q76 q77) (Cash.L.negD _ _ _ q74 q71)
        have q80 := fun (q42 : Cash.L.D q48 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q24) q49 q51 (@Cash.Proof.left1 ℝ _ q44 q47 _ _ q44 (@Cash.Proof.cLeaf ℝ _ q46 _ _ rfl)
          (@Cash.Proof.azr ℝ _ q44)) _ _ _ _ (@Cash.L.topD ℝ q5 q24) q57 q78 q42 rfl
        have q81 := @Cash.L.unpackD ℝ q5 q48 Cash.Proof.Kind.ge (Cash.L.refute _ _ q80)
        let q83 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q11)) 1 Cash.Proof.eps
        let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
        let q85 := Cash.Proof.node (Cash.Proof.node q84 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q14
        have q86 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
        have q87 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q11) rfl
        have q88 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q11)
        have q89 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q40
        have q90 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q91 := Cash.Proof.left1 _ _ _ _ _ q90 (@Cash.Proof.azr ℝ q5 q84)
        have q92 := Cash.Proof.both _ _ _ _ _ _ _ q91 q37 (@Cash.Proof.azr ℝ q5 q84)
        have q93 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q86 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q12) q88 q87 q89 q92
        have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
        have q95 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Band.ell t.b)) q53 (@Cash.Proof.azr ℝ q5 q12)
        have q96 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q95 (Band.ell_pos t.b)
        have q97 := Cash.L.weaken _ 1 3 rfl (@Cash.L.packD ℝ _ q12 Cash.Proof.Kind.gt q96)
        have q98 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q94 q97
        have q99 := fun (q82 : Cash.L.D q85 3) => Cash.L.orClash _ _ _ _ q93 q98 q82
        have q100 := @Cash.L.unpackD ℝ q5 q85 Cash.Proof.Kind.eq (Cash.L.refute _ _ q99)
        let q102 := Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps
        let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q102
        let q104 := Cash.Proof.node q39 q103
        let q105 := Cash.Proof.node q44 q104
        have q106 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q107 := @Cash.Proof.cLeaf ℝ q5 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q108 := Cash.Proof.leaf ⟨0, 1, 0⟩ q102
        have q109 := @Cash.Proof.left1 ℝ _ q10 q108 q103 Cash.Proof.z q10 q107 (@Cash.Proof.azr ℝ q5 q10)
        have q110 := Cash.Proof.both _ _ _ _ _ _ _ q106 q109 (@Cash.Proof.azl ℝ q5 q10)
        have q111 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q24) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q26) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q8) q18 (@Cash.Proof.aj ℝ q5 q44 q103) q110
        have q112 := @Cash.L.weaken ℝ _ q8 1 3 rfl (Cash.L.refute _ _ q22)
        have q113 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q114 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q115 := @Cash.Proof.cLeaf ℝ q5 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q116 := @Cash.Proof.both ℝ _ q39 q103 q10 q108 Cash.Proof.z Cash.Proof.z Cash.Proof.z q114 q115 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        let q117 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
        let q118 := Cash.Proof.node q10 q108
        have q119 := @Cash.Proof.both ℝ _ q44 q104 q117 q118 Cash.Proof.z Cash.Proof.z Cash.Proof.z q113 q116 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q121 := fun (q101 : Cash.L.D q105 3) => Cash.L.orClash _ _ _ _ q111 q112 (Cash.L.negD _ _ _ q119 q101)
        have q122 := @Cash.L.unpackD ℝ q5 q105 Cash.Proof.Kind.eq (Cash.L.refute _ _ q121)
        have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q43) (@Eq.refl Bool true)
        have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
        have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q102) (@Eq.refl Bool true)
        have q126 := @Cash.Proof.mulL ℝ _ q39 q103 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q10 q108 q118 q124 q125 (@Cash.Proof.aj ℝ q5 q10 q108)
        have q127 := @Cash.Proof.mulL ℝ _ q44 q104 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q117 q118 (Cash.Proof.node q117 q118) q123 q126 (@Cash.Proof.aj ℝ q5 q117 q118)
        let q129 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.a 1 q25)
        let q130 := Cash.Proof.pre (Cash.L.Lg q129) 1 Cash.Proof.eps
        let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q130
        have q132 := Cash.Proof.preL t.a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q25)
        have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
        have q134 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t.a) (@Cash.Proof.normAtom ℝ q5 q2) q133
        have q135 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
        have q136 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ q12 _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (Band.ell t.b)) q87) q135
        have q137 := @Cash.Proof.aj ℝ q5 q129 (Cash.Proof.leaf ⟨0, 2, 0⟩ q11)
        have q139 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
        have q140 := Cash.Proof.left1 _ _ _ _ _ q139 (@Cash.Proof.azr ℝ q5 q129)
        have q141 := @Cash.Proof.cLeaf ℝ q5 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q142 := Cash.Proof.leaf ⟨1, 0, 0⟩ q130
        have q143 := Cash.Proof.left0 _ _ _ _ _ q141 (@Cash.Proof.azl ℝ q5 q142)
        have q144 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q94 (@Cash.L.packD ℝ _ q12 Cash.Proof.Kind.gt q96)
        have q145 := @Cash.Proof.cLeaf ℝ q5 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q146 := @Cash.Proof.cLeaf ℝ q5 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q147 := Cash.Proof.both _ _ _ _ _ _ _ q145 q146 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q152 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
        have q153 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q118
        have q154 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q145 q152) q153
        let q155 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q118
        have q156 := Cash.Proof.right1 _ _ _ _ _ q154 (@Cash.Proof.aj ℝ q5 q117 q155)
        let q157 := Cash.Proof.node q117 q155
        let q158 := Cash.Proof.node q14 q142
        have q159 := Cash.Proof.both _ _ _ _ _ _ _ q156 (@Cash.Proof.aj ℝ q5 q14 q142) (@Cash.Proof.aj ℝ q5 q157 q158)
        let q161 := Cash.Proof.node q10 q47
        have q162 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q47 q10) (@Cash.Proof.aj ℝ q5 q161 q108)
        let q163 := Cash.Proof.node q161 q108
        have q164 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q163
        let q165 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q163
        have q166 := Cash.Proof.both _ _ _ _ _ _ _ q113 (Cash.Proof.right1 _ _ _ _ _ q162 q164) (@Cash.Proof.azl ℝ q5 q165)
        have q167 := @Cash.Proof.right0 ℝ _ q157 q158 q48 q165 (Cash.Proof.node q165 q158) q166 (@Cash.Proof.aj ℝ q5 q165 q158)
        let q170 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
        let q171 := Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps
        let q172 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q170) (Cash.Proof.leaf ⟨0, 1, 0⟩ q171)
        have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
        have q174 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q86 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q173 q90
        let q175 := Cash.Proof.leaf ⟨1, 0, 0⟩ q171
        have q176 := @Cash.Proof.ajs ℝ q5 q175 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
        have q177 := @Cash.Proof.cLeaf ℝ q5 q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q178 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q179 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q170 q178 (@Cash.Proof.azl ℝ q5 q170)
        have q180 := Cash.Proof.both _ _ _ _ _ _ _ q179 q177 (@Cash.Proof.azr ℝ q5 q170)
        have q181 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q54) q174 q49 q52 q176 q180
        have q182 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q52 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q56))
        have q183 := fun (q169 : Cash.L.D q172 3) => Cash.L.orClash _ _ _ _ q181 q182 q169
        have q184 := @Cash.L.unpackD ℝ q5 q172 Cash.Proof.Kind.eq (Cash.L.refute _ _ q183)
        let q186 := Cash.Proof.node q103 (Cash.Proof.node q175 q131)
        have q189 := fun (q187 : Cash.L.D q129 6) => Cash.L.Product.conflict _ _ _ q133 1 1 _ (Cash.L.packD _ _ q56) (Cash.L.packD _ _ q20) q187 rfl
        have q190 := @Cash.L.weaken ℝ _ q129 1 3 rfl (Cash.L.refute _ _ q189)
        have q191 := @Cash.Proof.cLeaf ℝ q5 q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q192 := Cash.Proof.both _ _ _ _ _ _ _ q191 q146 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q193 := Cash.Proof.both _ _ _ _ _ _ _ q115 q192 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q195 := fun (q185 : Cash.L.D q186 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ q54 q26 q129 q175 q103 q142 _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q54) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q26)
          (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q129) q133 (@Cash.Proof.ajs ℝ _ q175 q103) (@Cash.Proof.both ℝ _ q108 _ q103 q175 _ q142 q142 q107 (@Cash.Proof.left0 ℝ _ _ q142 q175 _ q142 q177 (@Cash.Proof.azl ℝ q5 q142))
          (@Cash.Proof.azl ℝ q5 q142))) q190 (Cash.L.negD _ _ _ q193 q185)
        have q196 := @Cash.L.unpackD ℝ q5 q186 Cash.Proof.Kind.eq (Cash.L.refute _ _ q195)
        have q197 := Cash.Proof.hadd _ _ _ _ _ q184 q196 (@Cash.Proof.both ℝ _ _ _ q103 _ _ q131 _ (@Cash.Proof.left1 ℝ _ _ q170 q103 _ _ (@Cash.Proof.aj ℝ _ q170 q103) (@Cash.Proof.aj ℝ _ _ _))
          (@Cash.Proof.right0 ℝ _ q175 q131 _ _ q131 q177 (@Cash.Proof.azl ℝ _ q131)) (@Cash.Proof.aj ℝ _ _ q131))
        have q198 := @Cash.Proof.cLeaf ℝ q5 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q199 := Cash.Proof.left1 _ _ _ _ _ q198 (@Cash.Proof.azr ℝ q5 q10)
        have q200 := @Cash.Proof.both ℝ _ q161 q108 q170 q103 q10 Cash.Proof.z q10 q199 q107 (@Cash.Proof.azr ℝ q5 q10)
        let q201 := Cash.Proof.node q170 q103
        have q202 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q163 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q201 Cash.Proof.z q10 q10 q90 q200 (@Cash.Proof.azl ℝ q5 q10)
        have q203 := @Cash.Proof.cLeaf ℝ q5 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q204 := Cash.Proof.left1 _ _ _ _ _ q203 (@Cash.Proof.azr ℝ q5 q14)
        have q205 := @Cash.Proof.both ℝ _ q165 q158 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q201) q131 q10 q14 q15 q202 q204
          (@Cash.Proof.aj ℝ q5 q10 q14)
        have q207 := @Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q208 := Cash.Proof.both _ _ _ _ _ _ _ q114 q207 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q210 := fun (q1 : ¬t.a * q2 ≤ 2 * Band.ell t.b) => have q138 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q134 q136 q137) (Cash.Proof.negLE _ _ _ q1) :); have q149 := (fun (q128 : Cash.L.D
          (Cash.Proof.node q84 q131) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q129) q88 q140 q143 _ _ 1 6 (@Cash.L.topD ℝ q5 q129) q144 (Cash.L.packD _ _ q138) (Cash.L.negD _ _ _ q147 q128)
          (@Eq.refl Bool true) :); have q150 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q83) q142) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q147 (Cash.L.refute _ _ q149)) :); have q151 := (Cash.Proof.hadd _ _ _ _ _
          (Cash.Proof.heqMul _ _ _ q122 q127) q150 (@Cash.Proof.right0 ℝ _ _ q142 _ _ _ (@Cash.Proof.left1 ℝ _ q117 q118 _ _ _ (@Cash.Proof.ajs ℝ _ q118 _) (@Cash.Proof.aj ℝ _ q117 _)) (@Cash.Proof.aj ℝ _ _ q142)) :);
          have q160 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q100 q151 q159 :); have q168 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q81 q160 q167 :);
          have q206 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q168 q197 q205 :); have q209 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q41 q206 q208 :); (Cash.Proof.hfalse q209 :)
        exact Classical.byContradiction q210)
     | (set_option backward.isDefEq.respectTransparency false in
        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q3 := Band.mu t.b
        let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
        let q6 := Cash.Proof.pre t.b.b 1 Cash.Proof.eps
        let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
        let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
        let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
        let q10 := Cash.Proof.pre t.a 1 Cash.Proof.eps
        let q11 := Cash.Proof.leaf ⟨2, 0, 0⟩ q10
        let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
        let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
        let q14 := Cash.Proof.node q9 q13
        have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
        let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
        have q17 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q15 (@Cash.L.topD ℝ q5 q16)
        have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
          (Band.pos t.b)
        let q20 := Cash.Proof.pre t.b.a 1 Cash.Proof.eps
        have q21 := @Cash.Proof.cLeaf ℝ q5 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 t.b.a) q21
        have q23 := @Cash.Proof.ajs ℝ q5 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
        have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t.b.b) q22 q23
        have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (Band.lt t.b)
        have q26 := @Cash.Proof.cLeaf ℝ q5 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q27 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q29 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q30 := Cash.Proof.both _ _ _ _ _ _ _ q21 q29 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q31 := Cash.L.negD _ _ 2 q30 (Cash.L.negD _ _ 1 q28 (Cash.L.packD _ _ q25))
        let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
        have q33 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) q7 q32 Cash.Proof.z q7 q26 (@Cash.Proof.azl ℝ q5 q7)
        let q34 := Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps
        have q35 := @Cash.Proof.cLeaf ℝ q5 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q36 := Cash.Proof.left0 _ _ _ _ _ q35 (@Cash.Proof.azl ℝ q5 q9)
        have q37 := @Cash.Proof.cLeaf ℝ q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q38 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
        let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
        have q41 := @Cash.Proof.both ℝ _ q39 q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) q9 Cash.Proof.z Cash.Proof.z Cash.Proof.z q37 q38 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q42 := Cash.L.negD _ _ _ q41 (@Cash.L.topD ℝ q5 (Cash.Proof.node q39 q40))
        have q44 := fun (q18 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q32) q33 q36 _ 1 1 7 q18 (Cash.L.packD _ _ q19) q31 q42
          (@Eq.refl Bool true)
        have q45 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q10) rfl
        have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 t.a) q45
        have q47 := Cash.Proof.normSub _ _ _ _ _ q46 (@Cash.Proof.normNeg ℝ _ _ q7 _ (@Cash.Proof.normAtom ℝ q5 t.b.b) q27) (@Cash.Proof.aj ℝ _ q11 _)
        have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 (And.left (And.right (And.right (span t))))
        have q49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
        have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
        have q51 := Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@Cash.Proof.aj ℝ _ q16 _)
        have q52 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q51 (Cash.L.packD _ _ q48)
        have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
        have q54 := Cash.Proof.mulL _ _ _ _ _ _ q15 q53 (@Cash.Proof.aj ℝ _ q11 _)
        have q55 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q54 q52
        have q56 := Cash.Proof.left1 _ _ _ _ _ q29 (@Cash.Proof.azr ℝ q5 q11)
        let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
        have q58 := Cash.Proof.left0 _ _ _ _ _ q38 (@Cash.Proof.azl ℝ q5 q57)
        have q59 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q60 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        let q62 := Cash.Proof.node q40 q57
        have q64 := fun (q4 : Cash.L.D q14 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q56 q58 _ _ _ 2 q17 (Cash.L.refute _ _ q44) q55
          (@Cash.L.negD ℝ _ q14 q62 1 q61 q4) (@Eq.refl Bool true)
        have q65 := @Cash.L.unpackD ℝ q5 q62 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q61 (Cash.L.refute _ _ q64))
        let q67 := Cash.Proof.pre q3 1 q6
        let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
        let q69 := Cash.Proof.pre (Cash.L.Lg q68) 1 Cash.Proof.eps
        let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
        let q71 := Cash.Proof.pre q3 1 Cash.Proof.eps
        let q72 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)) 1 Cash.Proof.eps
        let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ q72
        let q74 := Cash.Proof.node q73 q40
        let q75 := Cash.Proof.node q70 q74
        have q76 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q6)
        have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
        have q78 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)
        let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
        have q80 := @Cash.Proof.cLeaf ℝ q5 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q81 := Cash.Proof.both _ _ _ _ _ _ _ q80 q38 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        let q82 := Cash.Proof.node q79 q9
        have q83 := @Cash.Proof.left1 ℝ _ q70 q74 q82 Cash.Proof.z q70 q81 (@Cash.Proof.azr ℝ q5 q70)
        have q84 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q78 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q68) q77 (@Cash.Proof.ajs ℝ q5 q9 q79) q83
        have q86 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
          (@Cash.Proof.azr ℝ _ _)) (Band.mu_pos t.b)
        have q88 := fun (q85 : Cash.L.D q68 6) => Cash.L.Product.conflict _ _ _ q77 _ 1 _ (Cash.L.refute _ _ q44) (Cash.L.packD _ _ q86) q85 rfl
        have q89 := @Cash.L.weaken ℝ _ q68 1 3 rfl (Cash.L.refute _ _ q88)
        have q90 := fun (q66 : Cash.L.D q75 3) => Cash.L.orClash _ _ _ _ q84 q89 q66
        have q91 := @Cash.L.unpackD ℝ q5 q75 Cash.Proof.Kind.eq (Cash.L.refute _ _ q90)
        have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q69) (@Eq.refl Bool true)
        have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q72) rfl
        have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
        have q95 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ q5 q79 q9)
        let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
        have q97 := Cash.Proof.mulL _ _ _ _ _ _ q92 q95 (@Cash.Proof.aj ℝ q5 q96 q82)
        let q99 := Cash.Proof.pre t.a 1 q71
        let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
        let q101 := Cash.Proof.pre (Cash.L.Lg q100) 1 Cash.Proof.eps
        let q102 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
        let q103 := Cash.Proof.pre (Cash.L.Lg q16) 1 Cash.Proof.eps
        let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q103
        let q105 := Cash.Proof.node q79 (Cash.Proof.node q102 q104)
        have q106 := Cash.Proof.preL t.a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q71)
        have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
        have q108 := @Cash.Proof.cLeaf ℝ q5 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
        have q110 := Cash.Proof.left1 _ _ _ _ _ q108 (@Cash.Proof.azr ℝ q5 q109)
        have q111 := Cash.Proof.both _ _ _ _ _ _ _ q80 q110 (@Cash.Proof.azl ℝ q5 q109)
        have q112 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q16) q78 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q100) q107 (@Cash.Proof.ajs ℝ q5 q104 q79) q111
        have q114 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q115 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t.a) q114 (@Cash.Proof.azr ℝ q5 q16)
        have q116 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q115 (And.left (span t))
        have q118 := fun (q113 : Cash.L.D q100 6) => Cash.L.Product.conflict _ _ _ q107 1 1 _ (Cash.L.packD _ _ q116) (Cash.L.packD _ _ q86) q113 rfl
        have q119 := @Cash.L.weaken ℝ _ q100 1 3 rfl (Cash.L.refute _ _ q118)
        have q120 := @Cash.Proof.cLeaf ℝ q5 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q121 := @Cash.Proof.cLeaf ℝ q5 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q122 := @Cash.Proof.cLeaf ℝ q5 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q103
        have q124 := @Cash.Proof.both ℝ _ q102 q104 q109 q123 Cash.Proof.z Cash.Proof.z Cash.Proof.z q121 q122 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q125 := Cash.Proof.both _ _ _ _ _ _ _ q120 q124 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q127 := fun (q98 : Cash.L.D q105 3) => Cash.L.orClash _ _ _ _ q112 q119 (Cash.L.negD _ _ _ q125 q98)
        have q128 := @Cash.L.unpackD ℝ q5 q105 Cash.Proof.Kind.eq (Cash.L.refute _ _ q127)
        have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q72) rfl
        have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q101) rfl
        have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q103) (@Eq.refl Bool true)
        let q132 := Cash.Proof.node q109 q123
        have q133 := @Cash.Proof.mulL ℝ _ q102 q104 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q109 q123 q132 q130 q131 (@Cash.Proof.aj ℝ q5 q109 q123)
        have q134 := Cash.Proof.mulL _ _ _ _ _ _ q129 q133 (@Cash.Proof.aj ℝ q5 q73 q132)
        let q136 := Cash.Proof.pre (Band.ell t.b) 1 Cash.Proof.eps
        let q137 := Cash.Proof.leaf ⟨1, 0, 0⟩ q136
        let q138 := Cash.Proof.pre (Cash.L.Lg q137) 1 Cash.Proof.eps
        let q139 := Cash.Proof.leaf ⟨0, 1, 0⟩ q138
        let q140 := Cash.Proof.node q70 q139
        have q141 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Band.ell t.b)) q114 (@Cash.Proof.azr ℝ q5 q137)
        have q142 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q141 (Band.ell_pos t.b)
        have q143 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t.b.b) (@Cash.Proof.normAtom ℝ q5 q3) q77
        have q144 := @Cash.Proof.cLeaf ℝ q5 q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q145 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Band.ell t.b)) q144
        let q146 := Cash.Proof.leaf ⟨0, 1, 0⟩ q136
        have q147 := Cash.Proof.normSub _ _ _ _ _ q143 q145 (@Cash.Proof.ajs ℝ q5 q68 q146)
        have q148 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q147 (And.right (band_ell t.b))
        have q149 := @Cash.Proof.cLeaf ℝ q5 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q150 := @Cash.Proof.cLeaf ℝ q5 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        let q151 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
        have q152 := @Cash.Proof.both ℝ _ q146 q68 q137 q151 Cash.Proof.z Cash.Proof.z Cash.Proof.z q149 q150 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q153 := @Cash.Proof.cLeaf ℝ q5 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q154 := @Cash.Proof.both ℝ _ q137 q151 q146 q68 Cash.Proof.z Cash.Proof.z Cash.Proof.z q144 q153 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q155 := Cash.L.negD _ _ 6 q154 (Cash.L.negD _ _ 5 q152 (Cash.L.packD _ _ q148))
        have q156 := Cash.Proof.left0 _ _ _ _ _ q149 (@Cash.Proof.azl ℝ q5 q68)
        have q157 := @Cash.Proof.cLeaf ℝ q5 q138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q158 := Cash.Proof.left1 _ _ _ _ _ q157 (@Cash.Proof.azr ℝ q5 q70)
        have q160 := fun (q135 : Cash.L.D q140 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q68) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q137) q156 q158 _ 1 5 _ (@Cash.L.topD ℝ q5 q68)
          (@Cash.L.packD ℝ _ q137 Cash.Proof.Kind.gt q142) q155 q135 (@Eq.refl Bool true)
        have q161 := @Cash.L.unpackD ℝ q5 q140 Cash.Proof.Kind.ge (Cash.L.refute _ _ q160)
        let q163 := Cash.Proof.leaf ⟨2, 0, 0⟩ q99
        let q164 := Cash.Proof.pre (Cash.L.Lg q163) 1 Cash.Proof.eps
        let q165 := Cash.Proof.leaf ⟨0, 1, 0⟩ q164
        let q166 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q165) q109
        have q167 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
        have q168 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q99) (@Eq.refl Bool true)
        have q169 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q109
        have q170 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q171 := Cash.Proof.leaf ⟨1, 0, 0⟩ q164
        have q172 := Cash.Proof.left0 _ _ _ _ _ q170 (@Cash.Proof.azl ℝ q5 q171)
        have q173 := Cash.Proof.both _ _ _ _ _ _ _ q172 q121 (@Cash.Proof.azr ℝ q5 q171)
        have q174 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q167 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q100) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q163) q168 q169 q173
        have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q99) (@Eq.refl Bool true)
        have q176 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q175 q119
        have q177 := @Cash.Proof.cLeaf ℝ q5 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q178 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q179 := @Cash.Proof.cLeaf ℝ q5 q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q180 := Cash.Proof.both _ _ _ _ _ _ _ q178 q179 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q181 := Cash.Proof.both _ _ _ _ _ _ _ q180 q177 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q183 := fun (q162 : Cash.L.D q166 3) => Cash.L.orClash _ _ _ _ q174 q176 (Cash.L.negD _ _ _ q181 q162)
        have q184 := @Cash.L.unpackD ℝ q5 q166 Cash.Proof.Kind.eq (Cash.L.refute _ _ q183)
        have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q101) rfl
        have q186 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
        have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q186 rfl
        have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q164) rfl
        have q189 := Cash.Proof.mulL _ _ _ _ _ _ q187 q188 (@Cash.Proof.aj ℝ _ _ q171)
        have q190 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q171) q102
        have q191 := Cash.Proof.heqMul _ _ _ q184 (Cash.Proof.mulL _ _ _ _ _ _ q189 q185 q190)
        have q192 := Cash.Proof.hadd _ _ _ _ _ q161 q191 (@Cash.Proof.both ℝ _ q70 q139 _ q102 _ _ _ (@Cash.Proof.aj ℝ _ q70 _) (@Cash.Proof.ajs ℝ _ q139 q102) (@Cash.Proof.aj ℝ _ _ _))
        have q193 := @Cash.Proof.aj ℝ q5 q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
        let q194 := Cash.Proof.node q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
        have q195 := Cash.Proof.right0 _ _ _ _ _ q193 (@Cash.Proof.aj ℝ q5 q194 q171)
        let q196 := Cash.Proof.node q194 q171
        have q197 := Cash.Proof.right1 _ _ _ _ _ q195 (@Cash.Proof.aj ℝ q5 q70 q196)
        have q198 := @Cash.Proof.left0 ℝ _ q109 q123 q102 Cash.Proof.z q123 q177 (@Cash.Proof.azl ℝ q5 q123)
        let q199 := Cash.Proof.node q123 q139
        have q200 := @Cash.Proof.right0 ℝ _ q102 q139 q132 q123 q199 q198 (@Cash.Proof.aj ℝ q5 q123 q139)
        let q201 := Cash.Proof.node q70 q196
        have q202 := Cash.Proof.both _ _ _ _ _ _ _ q197 q200 (@Cash.Proof.aj ℝ q5 q201 q199)
        have q203 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q128 q134) q192 q202
        have q204 := @Cash.Proof.cLeaf ℝ q5 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q205 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
        let q206 := Cash.Proof.node q9 q171
        have q207 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q206
        have q208 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q120 q205) (@Cash.Proof.aj ℝ q5 q9 q171) q207
        let q209 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q206
        have q210 := Cash.Proof.both _ _ _ _ _ _ _ q204 q208 (@Cash.Proof.azl ℝ q5 q209)
        have q211 := @Cash.Proof.right0 ℝ _ q201 q199 (Cash.Proof.node q96 q82) q209 (Cash.Proof.node q209 q199) q210 (@Cash.Proof.aj ℝ q5 q209 q199)
        have q212 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q91 q97) q203 q211
        let q214 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q104 q13)
        have q215 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q15 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q116))
        have q217 := fun (q213 : Cash.L.D q214 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ _ q16 q11 _ q104 q57 _ _ q167 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q16) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q11) q45
          (@Cash.Proof.aj ℝ _ _ q104) (@Cash.Proof.both ℝ _ _ _ _ q104 _ q57 q57 q170 (@Cash.Proof.left0 ℝ _ q123 q57 q104 _ q57 q108 (@Cash.Proof.azl ℝ q5 q57)) (@Cash.Proof.azl ℝ q5 q57))) q215 (@Cash.L.negD ℝ _ q214 _ 3
          (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q178 (@Cash.Proof.both ℝ _ q104 q13 q123 q57 _ _ _ q122 q60 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q213)
        have q218 := @Cash.L.unpackD ℝ q5 q214 Cash.Proof.Kind.eq (Cash.L.refute _ _ q217)
        let q220 := Cash.Proof.node q171 q139
        have q221 := @Cash.L.posScaleD ℝ _ q100 q163 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) 1 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q175 (Cash.L.refute _ _ q118)
        have q222 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normMul ℝ _ _ q3 q16 _ q100 (@Cash.Proof.normAtom ℝ q5 t.a) (@Cash.Proof.normAtom ℝ q5 q3) q107) q168
        have q223 := @Cash.Proof.cLeaf ℝ q5 q99 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
        let q224 := Cash.Proof.leaf ⟨0, 2, 0⟩ q99
        have q225 := @Cash.Proof.normNeg ℝ _ (2 * (t.a * q3)) q163 q224 q222 q223
        have q226 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Band.ell t.b)) q225 (@Cash.Proof.aj ℝ q5 q137 q224)
        have q228 := @Cash.Proof.cLeaf ℝ q5 q99 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
        have q229 := @Cash.Proof.left1 ℝ _ q137 q224 q163 Cash.Proof.z q137 q228 (@Cash.Proof.azr ℝ q5 q137)
        let q230 := Cash.Proof.leaf ⟨1, 0, 0⟩ q138
        have q231 := Cash.Proof.left0 _ _ _ _ _ q179 (@Cash.Proof.azl ℝ q5 q230)
        have q232 := @Cash.Proof.cLeaf ℝ q5 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q233 := Cash.Proof.both _ _ _ _ _ _ _ q232 q157 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        let q234 := Cash.Proof.node q165 q230
        have q239 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q206 _ q165 _ q9 q9 q170 (@Cash.Proof.left1 ℝ _ q9 q171 q165 _ q9 q232 (@Cash.Proof.azr ℝ _ q9)) (@Cash.Proof.azl ℝ q5 q9))
          (@Cash.Proof.both ℝ _ q123 q139 q104 _ _ q13 q13 q108 (@Cash.Proof.right1 ℝ _ q13 q230 q139 _ q13 q157 (@Cash.Proof.azr ℝ _ q13)) (@Cash.Proof.azl ℝ _ q13)) (@Cash.Proof.aj ℝ q5 q9 q13)
        have q241 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q242 := Cash.Proof.both _ _ _ _ _ _ _ q38 q241 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
        have q244 := fun (q1 : ¬Band.ell t.b ≤ 2 * (t.a * q3)) => have q227 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q226 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q236 := (fun (q219 : Cash.L.D q220 5) =>
          Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q137) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q163) q229 q231 _ _ 1 6 (@Cash.L.topD ℝ q5 q137) q221 (Cash.L.packD _ _ q227)
          (@Cash.L.negD ℝ _ q220 q234 5 q233 q219) (@Eq.refl Bool true) :); have q237 := (@Cash.L.unpackD ℝ q5 q234 Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q233 (Cash.L.refute _ _ q236)) :); have q238 := (Cash.Proof.hadd _ _ _ _ _ q218 q237
          (@Cash.Proof.both ℝ _ _ _ q165 q230 _ _ _ (@Cash.Proof.aj ℝ _ _ q165) (@Cash.Proof.left1 ℝ _ q104 q13 q230 _ _ (@Cash.Proof.aj ℝ _ q13 q230) (@Cash.Proof.aj ℝ _ q104 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
          have q240 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q212 q238 q239 :); have q243 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q65 q240 q242 :); (Cash.Proof.hfalse q243 :)
        exact Classical.byContradiction q244))

set_option maxHeartbeats 4000000 in
theorem rate : 0 < t.q ∧ t.q ≤ t.p := by
  change 0 < (t.m:ℝ) / t.L * t.p ∧ (t.m:ℝ) / t.L * t.p ≤ t.p
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : ℝ := Nat.cast t.m
                      let q3 : ℝ := Nat.cast t.L
                      let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let q6 := Cash.Proof.pre q2 1 Cash.Proof.eps
                      let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                      have q8 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q9 := Cash.Proof.left0 _ _ _ _ _ q8 (@Cash.Proof.azl ℝ q5 q7)
                      have q10 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                      have q11 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q11
                      have q13 := @Cash.Proof.ajs ℝ q5 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                      have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q12 q13
                      have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (And.left (mL t))
                      have q16 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q17 := Cash.Proof.both _ _ _ _ _ _ _ q8 q16 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q18 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q19 := Cash.Proof.both _ _ _ _ _ _ _ q11 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q20 := Cash.L.negD _ _ 6 q19 (Cash.L.negD _ _ 5 q17 (Cash.L.packD _ _ q15))
                      have q22 := fun (q4 : Cash.L.D q7 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q9
                        (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q4 q10 q20 (@Cash.L.topD ℝ _ _) rfl
                      let q24 := Cash.Proof.pre q3 1 Cash.Proof.eps
                      have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
                      let q27 := q3⁻¹
                      let q30 := Cash.Proof.pre q27 1 Cash.Proof.eps
                      let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                      let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q30)
                      have q34 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Wing.p t) 1 Cash.Proof.eps)
                      have q35 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL q27 _ _ _ 1 q34)
                      have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 (@Eq.refl Bool true)
                      have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q38 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Wing.p t) 1 Cash.Proof.eps))
                      have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p t)) q37 q38
                      have q40 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (And.left (price t))
                      have q41 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q30)
                      have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                      have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q27) q42
                      have q44 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 q3) q43) (@Cash.Proof.normAtom ℝ q5 (Wing.p t)) q36
                      let q45 := Cash.Proof.pre q2 1 (Cash.Proof.pre q27 1 (Cash.Proof.pre (Wing.p t) 1 Cash.Proof.eps))
                      have q46 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q44 q46) (@Cash.Proof.azl ℝ _ _)
                      have q49 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q53 (@Cash.Proof.azr ℝ q5 q7)
                      have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 (@Cash.Rules.natNonneg ℝ q5 t.m)
                      have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q27) q53 (@Cash.Proof.azr ℝ q5 q31)
                      have q63 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q63
                      have q65 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                      have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q64 q65
                      have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q53 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q5 t.L)
                      have q70 := fun (q62 : q3 < 0) => have q67 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q66 q62 :); have q69 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q67) (Cash.L.negD _ _ 5 q63 (Cash.L.packD _ _ q68)) :);
                        (Cash.L.botD _ q69 :)
                      have q72 := fun (q56 : Cash.L.D q31 2) => have q61 := (fun (q57 : 0 ≤ q27) => have q59 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 q57 :); have q60 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q59) q56 :);
                        (Cash.L.botD _ q60 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q5 q3)) q61 q70 :)
                      have q74 := fun (q52 : Cash.L.D q33 2) => Cash.L.Product.conflict _ _ _ q42 5 _ _ (@Cash.L.packD ℝ _ q7 Cash.Proof.Kind.ge q55) (Cash.L.refute _ _ q72) q52 rfl
                      have q87 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 q2 _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normNeg ℝ _ q2 q7 _ (@Cash.Proof.normAtom ℝ q5 q2) q16) (@Cash.Proof.aj ℝ _ _ _))
                        (And.left (And.right (mL t)))
                      have q88 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ q7 _ _ _ q63 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.packD _ _ q87)
                      have q89 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))
                      have q90 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q91 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) Cash.Proof.z q7 q90 (@Cash.Proof.azl ℝ q5 q7)
                      let q92 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                      have q93 := @Cash.Proof.cLeaf ℝ q5 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q94 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                      let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
                      have q96 := Cash.Proof.left0 _ _ _ _ _ q93 (@Cash.Proof.azl ℝ q5 q95)
                      have q97 := @Cash.Proof.cLeaf ℝ q5 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q98 := @Cash.Proof.cLeaf ℝ q5 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q99 := Cash.Proof.leaf ⟨1, 0, 0⟩ q92
                      let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q94
                      have q101 := @Cash.Proof.both ℝ _ q99 q100 (Cash.Proof.leaf ⟨0, 1, 0⟩ q92) q95 Cash.Proof.z Cash.Proof.z Cash.Proof.z q97 q98 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q102 := Cash.L.negD _ _ _ q101 (@Cash.L.topD ℝ q5 (Cash.Proof.node q99 q100))
                      have q104 := fun (q1 : ¬0 < q2 / q3 * Wing.p t) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q51 := (fun (q32 : Cash.L.D q33 1) =>
                        Cash.L.Product.conflict _ _ _ q36 _ 1 6 q32 (Cash.L.packD _ _ q40) (Cash.L.negD _ _ 5 q49 (Cash.L.packD _ _ q48)) rfl :); have q75 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q51) (Cash.L.refute _ _ q74) :);
                        have q77 := (fun (q29 : Cash.L.D q31 3) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q6 q30 _ _ _ _ (@Cash.Proof.preL ℝ _ q2 _ q30 q30 1 (@Cash.Proof.epsL ℝ _ q30)) rfl) _ _ _
                        (Cash.L.refute _ _ q22) q29 q75 rfl :); have q78 := (@Cash.L.weaken ℝ _ q31 4 6 rfl (Cash.L.refute _ _ q77) :); have q80 := (fun (q26 : 0 < q27) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                        (@Cash.Proof.normSub ℝ _ q27 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q27) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q26 :);
                        have q79 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q28) q78 :); (Cash.L.botD _ q79 :) :); have q85 := (fun (q23 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) 1) => have q84 := (fun (q81 : q3 ≤ 0) =>
                        have q82 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 q81 :); have q83 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q82) (Cash.L.negD _ _ _ q63 q23) :); (Cash.L.botD _ q83 :) :); (Or.elim
                        (And.left q25) q80 q84 :) :); have q86 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q85) (Cash.L.packD _ _ q68) :);
                        (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q89 q91 q96 _ _ 6 7 (Cash.L.refute _ _ q22) q86 q88 q102 (@Eq.refl Bool true) :)
                      exact Classical.byContradiction q104)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : ℝ := Nat.cast t.m
                      let q3 : ℝ := Nat.cast t.L
                      let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let q6 := Cash.Proof.pre q2 1 Cash.Proof.eps
                      let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                      let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                      let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                      let q10 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                      let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                      have q13 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q14 := Cash.Proof.left0 _ _ _ _ _ q13 (@Cash.Proof.azl ℝ q5 q7)
                      have q15 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                      have q16 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q16
                      have q18 := @Cash.Proof.ajs ℝ q5 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                      have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q17 q18
                      have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (And.left (mL t))
                      have q21 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q22 := Cash.Proof.both _ _ _ _ _ _ _ q13 q21 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q23 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q24 := Cash.Proof.both _ _ _ _ _ _ _ q16 q23 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q25 := Cash.L.negD _ _ 6 q24 (Cash.L.negD _ _ 5 q22 (Cash.L.packD _ _ q20))
                      have q27 := fun (q12 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q14
                        (@Cash.Proof.azr ℝ q5 q9) _ 1 5 _ q12 q15 q25 (@Cash.L.topD ℝ q5 q9) rfl
                      have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 q2 _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ q2 q7 _ (@Cash.Proof.normAtom ℝ q5 q2) q21) (@Cash.Proof.aj ℝ _ _ _))
                        (And.left (And.right (mL t)))
                      have q29 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q30 := Cash.Proof.both _ _ _ _ _ _ _ q29 q23 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q32 := fun (q4 : Cash.L.D (Cash.Proof.node q9 q11) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkGiven ℝ _ _ q3 _ _ (@Cash.Proof.normAtom ℝ _ q3)
                        (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ q7 _ _ q7 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q7)) (@Cash.Proof.left1 ℝ _ q9 q11 _ _ q9 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl)
                        (@Cash.Proof.azr ℝ _ q9)) _ _ 6 _ (Cash.L.refute _ _ q27) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q30 (Cash.L.packD _ _ q28)) q4 rfl
                      have q33 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q34 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                      have q37 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q36) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q35 (Cash.L.refute _ _ q32))
                      let q39 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
                      let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                      let q41 := q3⁻¹
                      let q42 := Cash.Proof.pre q41 1 Cash.Proof.eps
                      let q43 := Cash.Proof.pre q2 1 q42
                      let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                      let q45 := Cash.Proof.pre (Cash.L.Lg q44) 1 Cash.Proof.eps
                      let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
                      let q47 := Cash.Proof.node (Cash.Proof.node q9 q40) q46
                      have q48 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q42)
                      have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                      have q50 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ q41)) (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹))
                      have q51 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q52 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                      have q55 := Cash.Proof.left0 _ _ _ _ _ q53 (@Cash.Proof.azl ℝ q5 q54)
                      have q56 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q50 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q44) q49 (@Cash.Proof.aj ℝ q5 q9 q40) q55
                      have q59 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
                      have q67 := Cash.Proof.left1 _ _ _ _ _ q34 (@Cash.Proof.azr ℝ q5 q9)
                      have q69 := fun (q66 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7)
                        (@Cash.L.linkGiven ℝ _ _ q3 _ q36 (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ q7 _ _ q7 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q5 q7)) q67 _ _ 6 _
                        (Cash.L.refute _ _ q27) q66 (Cash.L.negD _ _ 5 q30 (Cash.L.packD _ _ q28)) (@Cash.L.topD ℝ _ _) rfl
                      have q71 := fun (q64 : q3 ≤ 0) => have q65 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.normNeg ℝ _ q3 _ _
                        (@Cash.Proof.normAtom ℝ _ q3) q29) (@Cash.Proof.azl ℝ _ _)) q64 :); have q70 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q65) (Cash.L.negD _ _ _ q29 (Cash.L.refute _ _ q69)) :); (Cash.L.botD _ q70 :)
                      have q72 := fun (q58 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q42) 6) => have q63 := (fun (q60 : 0 < q41) => have q61 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q41 _ _ _ _
                        (@Cash.Proof.normAtom ℝ _ q41) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q60 :); have q62 := (Cash.L.intersect _ 1 _
                        (Cash.L.packD _ _ q61) q58 :); (Cash.L.botD _ q62 :) :); (Or.elim (And.left q59) q63 q71 :)
                      have q74 := fun (q57 : Cash.L.D q44 6) => Cash.L.Product.conflict _ _ _ q49 _ _ _ (Cash.L.refute _ _ q27) (Cash.L.refute _ _ q72) q57 rfl
                      have q75 := @Cash.L.weaken ℝ _ q44 1 3 rfl (Cash.L.refute _ _ q74)
                      have q76 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q77 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q78 := Cash.Proof.both _ _ _ _ _ _ _ q33 q77 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q79 := Cash.Proof.both _ _ _ _ _ _ _ q78 q76 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q81 := fun (q38 : Cash.L.D q47 3) => Cash.L.orClash _ _ _ _ q56 q75 (Cash.L.negD _ _ _ q79 q38)
                      have q82 := @Cash.L.unpackD ℝ q5 q47 Cash.Proof.Kind.eq (Cash.L.refute _ _ q81)
                      let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Wing.p t) 1 q43)
                      let q85 := Cash.Proof.pre (Cash.L.Lg q84) 1 Cash.Proof.eps
                      let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
                      let q87 := Cash.Proof.pre (Wing.p t) 1 Cash.Proof.eps
                      let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q87
                      let q89 := Cash.Proof.pre (Cash.L.Lg q88) 1 Cash.Proof.eps
                      let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q89
                      let q91 := Cash.Proof.node q86 q90
                      have q92 := @Cash.Proof.cLeaf ℝ q5 q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q93 := Cash.Proof.left1 _ _ _ _ _ q92 (@Cash.Proof.azr ℝ q5 q84)
                      have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q95 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p t)) q94 (@Cash.Proof.azr ℝ q5 q88)
                      have q96 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q95 (And.left (price t))
                      have q97 := Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 q3) (@Cash.Proof.normMul ℝ _ q2 q41 q7 _ q44 (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ _ q41) q49)
                      have q98 := Cash.Proof.preR (Wing.p t) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q43)
                      have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
                      have q100 := Cash.Proof.normMul _ _ _ _ _ q97 (@Cash.Proof.normAtom ℝ q5 (Wing.p t)) q99
                      have q101 := @Cash.Proof.cLeaf ℝ q5 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p t)) q101
                      have q103 := @Cash.Proof.aj ℝ q5 q84 (Cash.Proof.leaf ⟨0, 1, 0⟩ q87)
                      let q110 := Cash.Proof.node q86 (Cash.Proof.node q46 q90)
                      have q111 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q44) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q88) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q84) q99
                        (@Cash.Proof.aj ℝ _ q54 _) (@Cash.Proof.left1 ℝ _ q86 _ _ _ q86 (@Cash.Proof.both ℝ _ q46 q90 q54 _ _ _ _ q76 (@Cash.Proof.cLeaf ℝ _ q89 _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q86))
                      have q114 := fun (q112 : Cash.L.D q84 6) => Cash.L.Product.conflict _ _ _ q99 _ 1 _ (Cash.L.refute _ _ q74) (Cash.L.packD _ _ q96) q112 rfl
                      have q115 := @Cash.L.weaken ℝ _ q84 1 3 rfl (Cash.L.refute _ _ q114)
                      have q116 := fun (q109 : Cash.L.D q110 3) => Cash.L.orClash _ _ _ _ q111 q115 q109
                      have q117 := @Cash.L.unpackD ℝ q5 q110 Cash.Proof.Kind.eq (Cash.L.refute _ _ q116)
                      have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q85) (@Eq.refl Bool true)
                      have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q45) (@Eq.refl Bool true)
                      have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q89) (@Eq.refl Bool true)
                      let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
                      have q122 := Cash.Proof.mulL _ _ _ _ _ _ q119 q120 (@Cash.Proof.aj ℝ q5 q54 q121)
                      have q123 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q85) (Cash.Proof.node q54 q121)
                      have q124 := Cash.Proof.heqMul _ _ _ q117 (Cash.Proof.mulL _ _ _ _ _ _ q118 q122 q123)
                      have q125 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q126 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q125
                      have q127 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹)) q77
                      have q128 := @Cash.Proof.ajs ℝ q5 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                      have q129 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q126 q127 q128) (And.right (And.right (Cash.L.Rules.inv q3)))
                      have q130 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ q11 q40 q36 _ _ _ q52 q34 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.packD _ _ q129)
                      have q131 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q40 q36) Cash.Proof.Kind.eq q130
                      have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q39) rfl
                      have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
                      have q134 := Cash.Proof.mulL _ _ _ _ _ _ q132 q133 (@Cash.Proof.aj ℝ _ _ q11)
                      have q135 := Cash.Proof.hadd _ _ _ _ _ q124 (Cash.Proof.heqMul _ _ _ q131 q134) (@Cash.Proof.both ℝ _ _ _ _ q11 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q11) (@Cash.Proof.aj ℝ _ _ _))
                      have q136 := @Cash.Proof.cLeaf ℝ q5 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q137 := Cash.Proof.left1 _ _ _ _ _ q77 (@Cash.Proof.azr ℝ q5 q9)
                      have q138 := Cash.Proof.both _ _ _ _ _ _ _ q137 q136 (@Cash.Proof.azr ℝ q5 q9)
                      have q139 := @Cash.Proof.cLeaf ℝ q5 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q140 := @Cash.Proof.both ℝ _ q46 q90 q54 q121 Cash.Proof.z Cash.Proof.z Cash.Proof.z q76 q139 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q141 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q54 q121) q11 (Cash.Proof.node q46 q90) Cash.Proof.z q11 q140 (@Cash.Proof.azl ℝ q5 q11)
                      have q142 := Cash.Proof.both _ _ _ _ _ _ _ q138 q141 (@Cash.Proof.aj ℝ q5 q9 q11)
                      have q145 := fun (q1 : ¬q2 / q3 * Wing.p t ≤ Wing.p t) => have q104 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q100 q102 q103) (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q106 := (fun
                        (q83 : Cash.L.D q91 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q84) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q88) q93 (@Cash.Proof.left1 ℝ _ q86 q90 _ _ q86
                        (@Cash.Proof.cLeaf ℝ _ q89 _ _ rfl) (@Cash.Proof.azr ℝ _ q86)) _ 1 1 _ (@Cash.L.topD ℝ q5 q84) (Cash.L.packD _ _ q96) (Cash.L.packD _ _ q104) q83 rfl :); have q107 := (@Cash.L.unpackD ℝ q5 q91 Cash.Proof.Kind.gt
                        (Cash.L.refute _ _ q106) :); have q108 := (Cash.Proof.hadd _ _ _ _ _ q82 q107 (@Cash.Proof.both ℝ _ _ q46 q86 q90 _ _ _ (@Cash.Proof.aj ℝ _ _ q86) (@Cash.Proof.aj ℝ _ q46 q90) (@Cash.Proof.aj ℝ _ _ _)) :);
                        have q143 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q108 q135 q142 :); have q144 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q143 (@Cash.Proof.both ℝ _ _ q36 q9 q11 _ _ _ q51 q125
                        (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q144 :)
                      exact Classical.byContradiction q145))

namespace Wing

theorem q_eq : t.q = t.m / (t.L:ℝ) * t.p := rfl

theorem high_a : t.high.a = t.L * t.b.a := Band.a_scale _ (by (set_option backward.isDefEq.respectTransparency false in
                                                               let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                               let q4 : ℝ := Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps
                                                               let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                               have q6 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q7 := Cash.Proof.left0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q3 q5)
                                                               have q8 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                                               have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q9
                                                               have q11 := @Cash.Proof.ajs ℝ q3 q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                               have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q10 q11
                                                               have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left (mL t))
                                                               have q14 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q15 := Cash.Proof.both _ _ _ _ _ _ _ q6 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                               have q16 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q17 := Cash.Proof.both _ _ _ _ _ _ _ q9 q16 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                               have q18 := Cash.L.negD _ _ 6 q17 (Cash.L.negD _ _ 5 q15 (Cash.L.packD _ _ q13))
                                                               have q20 := fun (q2 : Cash.L.D q5 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5)
                                                                 (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q7 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q8 q18 (@Cash.L.topD ℝ _ _) rfl
                                                               have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                                 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 t.L)
                                                               let q22 : ℝ := Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps
                                                               have q23 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q24 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) q24
                                                               have q26 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                                                               have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q25 q26
                                                               have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) (@Cash.Proof.normNeg ℝ _ _ q5 _
                                                                 (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q14) (@Cash.Proof.ajs ℝ _ _ _)) (Lm t)
                                                               have q31 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ q5 _ _ _ _ q16 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q30)
                                                               let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                                               have q33 := @Cash.Proof.left1 ℝ _ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) q32 Cash.Proof.z q5 q23 (@Cash.Proof.azr ℝ q3 q5)
                                                               let q34 := Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps
                                                               have q35 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               let q36 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
                                                               let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                                                               have q38 := Cash.Proof.left0 _ _ _ _ _ q35 (@Cash.Proof.azl ℝ q3 q37)
                                                               have q39 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q40 := @Cash.Proof.cLeaf ℝ q3 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                                                               let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
                                                               have q43 := @Cash.Proof.both ℝ _ q41 q42 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) q37 Cash.Proof.z Cash.Proof.z Cash.Proof.z q39 q40 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                               have q44 := Cash.L.negD _ _ _ q43 (@Cash.L.topD ℝ q3 (Cash.Proof.node q41 q42))
                                                               have q46 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast t.L))) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (Cash.Proof.negLT _ _ _ q1) :);
                                                                 have q29 := (Cash.L.intersect _ 5 6 (Cash.L.packD _ _ q21) (Cash.L.negD _ _ 5 q23 (Cash.L.packD _ _ q28)) :);
                                                                 (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q32) q33 q38 _ _ 6 7
                                                                    (Cash.L.refute _ _ q20) q29 q31 q44 (@Eq.refl Bool true) :)
                                                               exact Classical.byContradiction q46))

theorem high_b : t.high.b = t.L * t.b.b := Band.b_scale _ (by (set_option backward.isDefEq.respectTransparency false in
                                                               let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                               let q4 : ℝ := Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps
                                                               let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                               have q6 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q7 := Cash.Proof.left0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q3 q5)
                                                               have q8 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                                               have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q9
                                                               have q11 := @Cash.Proof.ajs ℝ q3 q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                               have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q10 q11
                                                               have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left (mL t))
                                                               have q14 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q15 := Cash.Proof.both _ _ _ _ _ _ _ q6 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                               have q16 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q17 := Cash.Proof.both _ _ _ _ _ _ _ q9 q16 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                               have q18 := Cash.L.negD _ _ 6 q17 (Cash.L.negD _ _ 5 q15 (Cash.L.packD _ _ q13))
                                                               have q20 := fun (q2 : Cash.L.D q5 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5)
                                                                 (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q7 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q8 q18 (@Cash.L.topD ℝ _ _) rfl
                                                               have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                                 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 t.L)
                                                               let q22 : ℝ := Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps
                                                               have q23 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q24 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) q24
                                                               have q26 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                                                               have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q25 q26
                                                               have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) (@Cash.Proof.normNeg ℝ _ _ q5 _
                                                                 (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q14) (@Cash.Proof.ajs ℝ _ _ _)) (Lm t)
                                                               have q31 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ q5 _ _ _ _ q16 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q30)
                                                               let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                                               have q33 := @Cash.Proof.left1 ℝ _ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) q32 Cash.Proof.z q5 q23 (@Cash.Proof.azr ℝ q3 q5)
                                                               let q34 := Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps
                                                               have q35 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               let q36 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
                                                               let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                                                               have q38 := Cash.Proof.left0 _ _ _ _ _ q35 (@Cash.Proof.azl ℝ q3 q37)
                                                               have q39 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q40 := @Cash.Proof.cLeaf ℝ q3 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                                                               let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
                                                               have q43 := @Cash.Proof.both ℝ _ q41 q42 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) q37 Cash.Proof.z Cash.Proof.z Cash.Proof.z q39 q40 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                               have q44 := Cash.L.negD _ _ _ q43 (@Cash.L.topD ℝ q3 (Cash.Proof.node q41 q42))
                                                               have q46 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast t.L))) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (Cash.Proof.negLT _ _ _ q1) :);
                                                                 have q29 := (Cash.L.intersect _ 5 6 (Cash.L.packD _ _ q21) (Cash.L.negD _ _ 5 q23 (Cash.L.packD _ _ q28)) :);
                                                                 (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q32) q33 q38 _ _ 6 7
                                                                    (Cash.L.refute _ _ q20) q29 q31 q44 (@Eq.refl Bool true) :)
                                                               exact Classical.byContradiction q46))

theorem high_mu : t.high.mu = t.b.mu / t.L := Band.mu_scale _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                   let q4 : ℝ := Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps
                                                                   let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                                   have q6 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q7 := Cash.Proof.left0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q3 q5)
                                                                   have q8 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                                                   have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q9
                                                                   have q11 := @Cash.Proof.ajs ℝ q3 q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q10 q11
                                                                   have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left (mL t))
                                                                   have q14 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q15 := Cash.Proof.both _ _ _ _ _ _ _ q6 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q16 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q17 := Cash.Proof.both _ _ _ _ _ _ _ q9 q16 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q18 := Cash.L.negD _ _ 6 q17 (Cash.L.negD _ _ 5 q15 (Cash.L.packD _ _ q13))
                                                                   have q20 := fun (q2 : Cash.L.D q5 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5)
                                                                     (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q7 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q8 q18 (@Cash.L.topD ℝ _ _) rfl
                                                                   have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                     (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 t.L)
                                                                   let q22 : ℝ := Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps
                                                                   have q23 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q24 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) q24
                                                                   have q26 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                                                                   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q25 q26
                                                                   have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) (@Cash.Proof.normNeg ℝ _ _ q5 _
                                                                     (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q14) (@Cash.Proof.ajs ℝ _ _ _)) (Lm t)
                                                                   have q31 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ q5 _ _ _ _ q16 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q30)
                                                                   let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                                                   have q33 := @Cash.Proof.left1 ℝ _ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) q32 Cash.Proof.z q5 q23 (@Cash.Proof.azr ℝ q3 q5)
                                                                   let q34 := Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps
                                                                   have q35 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let q36 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
                                                                   let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                                                                   have q38 := Cash.Proof.left0 _ _ _ _ _ q35 (@Cash.Proof.azl ℝ q3 q37)
                                                                   have q39 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q40 := @Cash.Proof.cLeaf ℝ q3 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                                                                   let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
                                                                   have q43 := @Cash.Proof.both ℝ _ q41 q42 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) q37 Cash.Proof.z Cash.Proof.z Cash.Proof.z q39 q40 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q44 := Cash.L.negD _ _ _ q43 (@Cash.L.topD ℝ q3 (Cash.Proof.node q41 q42))
                                                                   have q46 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast t.L))) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (Cash.Proof.negLT _ _ _ q1) :);
                                                                     have q29 := (Cash.L.intersect _ 5 6 (Cash.L.packD _ _ q21) (Cash.L.negD _ _ 5 q23 (Cash.L.packD _ _ q28)) :);
                                                                     (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q32) q33 q38 _ _ 6 7
                                                                        (Cash.L.refute _ _ q20) q29 q31 q44 (@Eq.refl Bool true) :)
                                                                   exact Classical.byContradiction q46))

theorem high_ell : t.high.ell = t.b.ell := Band.ell_scale _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                 let q4 : ℝ := Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps
                                                                 let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                                 have q6 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q7 := Cash.Proof.left0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q3 q5)
                                                                 have q8 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                                                 have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q9
                                                                 have q11 := @Cash.Proof.ajs ℝ q3 q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                 have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q10 q11
                                                                 have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left (mL t))
                                                                 have q14 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q15 := Cash.Proof.both _ _ _ _ _ _ _ q6 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                 have q16 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q17 := Cash.Proof.both _ _ _ _ _ _ _ q9 q16 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                 have q18 := Cash.L.negD _ _ 6 q17 (Cash.L.negD _ _ 5 q15 (Cash.L.packD _ _ q13))
                                                                 have q20 := fun (q2 : Cash.L.D q5 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5)
                                                                   (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q7 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q8 q18 (@Cash.L.topD ℝ _ _) rfl
                                                                 have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                   (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 t.L)
                                                                 let q22 : ℝ := Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps
                                                                 have q23 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q24 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) q24
                                                                 have q26 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                                                                 have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q25 q26
                                                                 have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) (@Cash.Proof.normNeg ℝ _ _ q5 _
                                                                   (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q14) (@Cash.Proof.ajs ℝ _ _ _)) (Lm t)
                                                                 have q31 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ q5 _ _ _ _ q16 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q30)
                                                                 let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                                                 have q33 := @Cash.Proof.left1 ℝ _ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) q32 Cash.Proof.z q5 q23 (@Cash.Proof.azr ℝ q3 q5)
                                                                 let q34 := Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps
                                                                 have q35 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 let q36 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
                                                                 let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                                                                 have q38 := Cash.Proof.left0 _ _ _ _ _ q35 (@Cash.Proof.azl ℝ q3 q37)
                                                                 have q39 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q40 := @Cash.Proof.cLeaf ℝ q3 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                                                                 let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
                                                                 have q43 := @Cash.Proof.both ℝ _ q41 q42 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) q37 Cash.Proof.z Cash.Proof.z Cash.Proof.z q39 q40 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                 have q44 := Cash.L.negD _ _ _ q43 (@Cash.L.topD ℝ q3 (Cash.Proof.node q41 q42))
                                                                 have q46 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast t.L))) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (Cash.Proof.negLT _ _ _ q1) :);
                                                                   have q29 := (Cash.L.intersect _ 5 6 (Cash.L.packD _ _ q21) (Cash.L.negD _ _ 5 q23 (Cash.L.packD _ _ q28)) :);
                                                                   (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q32) q33 q38 _ _ 6 7
                                                                      (Cash.L.refute _ _ q20) q29 q31 q44 (@Eq.refl Bool true) :)
                                                                 exact Classical.byContradiction q46))

set_option maxHeartbeats 4000000 in
theorem high_ratio : t.high.b ≤ 2*t.high.a := by
  rw [high_b,high_a]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast t.L
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q5 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)
   have q6 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q7 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) q7 rfl
   have q9 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨204374, 0, 0⟩) (⟨1, 0, 0⟩) (⟨204374, 0, 0⟩) q9 rfl
   have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000, 0⟩) (⟨50000, 0, 0⟩) rfl
   have q12 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨204374, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q13 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.hpos ℝ q4 (⟨17, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q8 q10 (Cash.Proof.left1 _ _ _ _ _ q11 q12) (@Eq.refl Bool true)
   have q14 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨204374, 0, 0⟩) (⟨1, 0, 204373⟩) (⟨1, 0, 0⟩) q14 rfl
   have q16 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨1, 0, 204373⟩) (⟨0, 25000, 102186⟩) q16 rfl
   have q18 := Cash.Proof.mulL _ _ _ _ _ _ q15 q17 (@Cash.Proof.aj ℝ _ _ _)
   have q19 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 204373⟩) rfl) q18 (Cash.L.packD _ _ q13)
   have q20 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 25000, 102186⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q19
   have q21 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
   have q22 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q23 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q24 := Cash.L.log2Upper _ _ q6 (Cash.Proof.left1 _ _ _ _ _ q22 q23)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q14 rfl
   have q27 := Cash.Proof.mulL _ _ _ _ _ _ q25 q26 (@Cash.Proof.aj ℝ _ _ _)
   have q28 := Cash.L.posScaleD _ _ _ 1 q21 q27 (Cash.L.packD _ _ q24)
   have q29 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q28
   have q30 := @Cash.Proof.hpos ℝ q4 (⟨1173328082898069242056209, 0, 425777463549999999⟩) rfl
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1173328082898069242056209, 0, 425777463549999999⟩) (⟨1173328082898069242056209, 0, 425777463549999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1173328082898069242056209, 0, 425777463549999999⟩) (⟨0, 33855091669579422, 8515549270⟩) q14 rfl
   have q33 := Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj ℝ _ _ _)
   let q35 := Cash.Proof.pre t.b.a 1 Cash.Proof.eps
   let q36 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)) 1 Cash.Proof.eps
   let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   let q38 := Cash.Proof.leaf ⟨17, 0, 9⟩ q35
   let q39 := Cash.Proof.pre (Cash.L.Lg q38) 1 Cash.Proof.eps
   let q40 := Cash.Proof.node (Cash.Proof.node q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 9⟩) (⟨10, 0, 0⟩) (⟨17, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q42 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q44 := Cash.L.assemble _ _ _ _ _ _ q6 q42 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q43 (@Cash.Proof.aj ℝ _ _ _)
   have q45 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q46 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q47 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q48 := Cash.Proof.both _ _ _ _ _ _ _ q22 (Cash.Proof.left1 _ _ _ _ _ q45 q46) q47
   have q49 := Cash.L.ratio _ _ _ _ _ _ q5 q44 (@Cash.Proof.hpos ℝ q4 (⟨17, 0, 9⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) q41 q48
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 9⟩) (⟨1, 0, 0⟩) (⟨17, 0, 9⟩) (@Cash.Proof.epsL ℝ q4 q35) rfl
   have q51 := @Cash.Proof.cLeaf ℝ q4 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q52 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q51 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q54 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   have q57 := Cash.Proof.left1 _ _ _ _ _ q55 (@Cash.Proof.azr ℝ q4 q56)
   have q58 := Cash.Proof.both _ _ _ _ _ _ _ q54 q57 (@Cash.Proof.azl ℝ q4 q56)
   have q59 := Cash.Proof.both _ _ _ _ _ _ _ q53 q58 (@Cash.Proof.azl ℝ q4 q56)
   have q60 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q49 (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q38) q50 (@Cash.Proof.left0 ℝ _ _ _ q37 _ _ (@Cash.Proof.ajs ℝ _ _ q37) (@Cash.Proof.aj ℝ _ _ _)) q59
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17, 0, 9⟩) (⟨17, 0, 9⟩) (@Cash.Proof.epsR ℝ q4 q35) rfl
   have q62 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (Band.pos t.b)
   have q63 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨17, 0, 9⟩) rfl) q61 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q62))
   have q64 := @Cash.Proof.cLeaf ℝ q4 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := @Cash.Proof.both ℝ _ q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q64 q22 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q66 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q68 := Cash.Proof.both _ _ _ _ _ _ _ q67 q45 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q69 := Cash.Proof.both _ _ _ _ _ _ _ q66 q68 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q70 := Cash.Proof.both _ _ _ _ _ _ _ q65 q69 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q72 := fun (q34 : Cash.L.D q40 3) => Cash.L.orClash _ _ _ _ q60 q63 (Cash.L.negD _ _ _ q70 q34)
   have q73 := @Cash.L.unpackD ℝ q4 q40 Cash.Proof.Kind.eq (Cash.L.refute _ _ q72)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25000, 0, 102186⟩) (⟨25000, 0, 102186⟩) q16 rfl
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25000, 0, 102186⟩) (⟨0, 25000, 102186⟩) (@Cash.Proof.epsR ℝ q4 q39) rfl
   have q76 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25000, 0, 102186⟩) (⟨0, 25000, 102186⟩) q76 rfl
   have q78 := Cash.Proof.mulL _ _ _ _ _ _ q75 q77 (@Cash.Proof.aj ℝ _ _ _)
   let q79 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 25000, 102186⟩ q39) (Cash.Proof.leaf ⟨0, 25000, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q80 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨25000, 0, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q79
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25000, 0, 102186⟩) (⟨25000, 0, 102186⟩) (@Cash.Proof.epsR ℝ q4 q36) (@Eq.refl Bool true)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25000, 0, 102186⟩) (⟨0, 25000, 102186⟩) q14 rfl
   let q83 := Cash.Proof.leaf ⟨25000, 0, 102186⟩ q36
   have q84 := @Cash.Proof.aj ℝ q4 q83 (Cash.Proof.leaf ⟨0, 25000, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q85 := Cash.Proof.node (Cash.Proof.leaf ⟨25000, 0, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q79
   have q86 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q83 (Cash.Proof.leaf ⟨0, 25000, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q85
   have q87 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q84) (Cash.Proof.mulL _ _ _ _ _ _ q74 q78 q80) q86
   have q88 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
   have q89 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q90 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q91 := Cash.L.log2Lower _ _ q6 (Cash.Proof.left0 _ _ _ _ _ q89 q90)
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q89 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q14 rfl
   have q95 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ _ _ _)
   have q96 := Cash.L.posScaleD _ _ _ 2 q88 q95 (Cash.L.negD _ _ 1 q92 (Cash.L.packD _ _ q91))
   have q97 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q99 := Cash.Proof.both _ _ _ _ _ _ _ q97 q98 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q100 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q99 q96)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1173328082898069242056209, 0, 425777463549999999⟩) (⟨0, 1173328082898069242056209, 425777463549999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1173328082898069242056209, 0, 425777463549999999⟩) (⟨33855092158005151, 0, 8515549270⟩) q14 rfl
   have q103 := Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@Cash.Proof.aj ℝ _ _ _)
   have q104 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 25000, 102186⟩) (⟨33855092158005151, 0, 8515549270⟩) (⟨33855090074680151, 0, 8515549270⟩) rfl
   have q105 := @Cash.Proof.aj ℝ q4 q83 (Cash.Proof.leaf ⟨33855090074680151, 0, 8515549270⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q106 := Cash.Proof.node q83 (Cash.Proof.leaf ⟨33855090074680151, 0, 8515549270⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q107 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1173328082898069242056209, 425777463549999999⟩ Cash.Proof.eps) q106
   have q108 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q104 q105) q107
   have q109 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1173328082898069242056209, 425777463549999999⟩ Cash.Proof.eps) q106) q85
   have q110 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q73 q87) (Cash.Proof.hmul _ _ _ _ _ q100 q30 q103) (Cash.Proof.left0 _ _ _ _ _ q108 q109)
   let q112 := Cash.Proof.pre t.b.b 1 Cash.Proof.eps
   let q113 := Cash.Proof.pre q2 1 q112
   let q114 := Cash.Proof.leaf ⟨1, 0, 0⟩ q113
   let q115 := Cash.Proof.pre (Cash.L.Lg q114) 1 Cash.Proof.eps
   let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q115
   let q117 := Cash.Proof.pre q2 1 q35
   let q118 := Cash.Proof.leaf ⟨2, 0, 0⟩ q117
   let q119 := Cash.Proof.pre (Cash.L.Lg q118) 1 Cash.Proof.eps
   let q120 := Cash.Proof.leaf ⟨0, 1, 0⟩ q119
   let q121 := Cash.Proof.node q116 q120
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q117) rfl
   let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q117
   have q125 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q35)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q129 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q112)
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q129 rfl
   let q132 := Cash.Proof.leaf ⟨1, 0, 0⟩ q112
   have q133 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q134 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 t.b.a) q133
   have q135 := @Cash.Proof.aj ℝ q4 q132 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
   have q136 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t.b.b) q134 q135
   have q137 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q136 (Band.lt t.b)
   have q138 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
   have q139 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q140 := @Cash.Proof.left1 ℝ _ q132 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) Cash.Proof.z q132 q139 (@Cash.Proof.azr ℝ q4 q132)
   let q141 := Cash.Proof.pre (Cash.L.Lg q132) 1 Cash.Proof.eps
   have q142 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q141)
   have q143 := @Cash.Proof.cLeaf ℝ q4 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q144 := Cash.Proof.leaf ⟨0, 1, 0⟩ q141
   have q145 := @Cash.Proof.both ℝ _ q37 q144 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) (Cash.Proof.leaf ⟨1, 0, 0⟩ q141) Cash.Proof.z Cash.Proof.z Cash.Proof.z q64 q143 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q146 := Cash.L.negD _ _ _ q145 (@Cash.L.topD ℝ q4 (Cash.Proof.node q37 q144))
   have q148 := fun (q131 : Cash.L.D q132 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q132) q138 q140 (Cash.Proof.left0 _ _ _ _ _ q51 q142) _ 1 1 7 q131 (Cash.L.packD _ _ q62)
     (Cash.L.packD _ _ q137) q146 (@Eq.refl Bool true)
   have q151 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q152 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q151 (@Cash.Proof.azr ℝ q4 q128)
   have q153 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q152 (@Cash.Rules.natNonneg ℝ q4 t.L)
   have q155 := fun (q150 : Cash.L.D q124 2) => Cash.L.Product.conflict _ _ _ q126 5 1 _ (Cash.L.packD _ _ q153) (Cash.L.packD _ _ q62) q150 rfl
   have q156 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q122 (Cash.L.refute _ _ q155)
   have q157 := @Cash.Proof.normMul ℝ _ q2 t.b.b q128 q132 q114 (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 t.b.b) q130
   have q158 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q117) rfl
   have q159 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normMul ℝ _ q2 _ q128 _ q124 (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 t.b.a) q126) q158
   have q160 := @Cash.Proof.cLeaf ℝ q4 q117 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q161 := @Cash.Proof.normNeg ℝ _ (2 * (q2 * t.b.a)) q118 (Cash.Proof.leaf ⟨0, 2, 0⟩ q117) q159 q160
   have q162 := Cash.Proof.normSub _ _ _ _ _ q157 q161 (@Cash.Proof.ajs ℝ _ q114 _)
   have q164 := @Cash.Proof.cLeaf ℝ q4 q117 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q165 := @Cash.Proof.cLeaf ℝ q4 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q166 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q117) q114 q118 (Cash.Proof.leaf ⟨0, 1, 0⟩ q113) Cash.Proof.z Cash.Proof.z Cash.Proof.z q164 q165 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q117) rfl
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q113) (@Eq.refl Bool true)
   have q169 := @Cash.Proof.aj ℝ q4 q124 (Cash.Proof.leaf ⟨0, 1, 1⟩ q113)
   have q171 := @Cash.Proof.cLeaf ℝ q4 q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q172 := @Cash.Proof.cLeaf ℝ q4 q113 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q173 := @Cash.Proof.both ℝ _ q124 (Cash.Proof.leaf ⟨0, 1, 1⟩ q113) (Cash.Proof.leaf ⟨0, 1, 0⟩ q117) (Cash.Proof.leaf ⟨1, 0, 1⟩ q113) Cash.Proof.z Cash.Proof.z Cash.Proof.z q171 q172 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q117) rfl
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q113) rfl
   have q176 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ q117) q114
   have q178 := Cash.Proof.left0 _ _ _ _ _ q164 (@Cash.Proof.azl ℝ q4 q114)
   have q179 := @Cash.Proof.cLeaf ℝ q4 q119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q180 := @Cash.Proof.left1 ℝ _ q116 q120 (Cash.Proof.leaf ⟨1, 0, 0⟩ q119) Cash.Proof.z q116 q179 (@Cash.Proof.azr ℝ q4 q116)
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25000, 0, 102186⟩) (⟨25000, 0, 102186⟩) (@Cash.Proof.epsR ℝ q4 q115) (@Eq.refl Bool true)
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25000, 0, 102186⟩) (⟨0, 25000, 102186⟩) (@Cash.Proof.epsR ℝ q4 q119) (@Eq.refl Bool true)
   let q193 := Cash.Proof.leaf ⟨25000, 0, 102186⟩ q115
   let q194 := Cash.Proof.leaf ⟨0, 25000, 102186⟩ q119
   have q195 := Cash.Proof.mulL _ _ _ _ _ _ q191 q192 (@Cash.Proof.aj ℝ q4 q193 q194)
   have q198 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1173328082898069242056209, 0, 425777463549999999⟩) (⟨0, 1173328082898069242056209, 425777463549999999⟩) rfl
   have q199 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 33855091669579422, 8515549270⟩) (⟨33855090074680151, 0, 8515549270⟩) (⟨0, 1594899271, 8515549270⟩) rfl
   have q200 := @Cash.Proof.aj ℝ q4 q83 (Cash.Proof.leaf ⟨0, 1594899271, 8515549270⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q201 := Cash.Proof.node q83 (Cash.Proof.leaf ⟨0, 1594899271, 8515549270⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q202 := Cash.Proof.node q193 q194
   have q203 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q199 q200) (@Cash.Proof.aj ℝ q4 q201 q202)
   let q204 := Cash.Proof.node q201 q202
   have q205 := Cash.Proof.both _ _ _ _ _ _ _ q198 q203 (@Cash.Proof.azl ℝ q4 q204)
   have q206 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1173328082898069242056209, 425777463549999999⟩ Cash.Proof.eps) (Cash.Proof.node q106 q202)) q85 (Cash.Proof.node (Cash.Proof.leaf
     ⟨1173328082898069242056209, 0, 425777463549999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 33855091669579422, 8515549270⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q204
     (Cash.Proof.node q204 q85) q205 (@Cash.Proof.aj ℝ q4 q204 q85)
   let q209 := Cash.Proof.pre (Cash.L.Lg q124) 1 Cash.Proof.eps
   let q210 := Cash.Proof.pre (Cash.L.Lg q128) 1 Cash.Proof.eps
   let q211 := Cash.Proof.leaf ⟨1, 0, 0⟩ q210
   let q212 := Cash.Proof.node q37 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q209) q211)
   have q213 := @Cash.Proof.cLeaf ℝ q4 q210 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q214 := Cash.Proof.leaf ⟨1, 0, 0⟩ q209
   have q215 := Cash.Proof.left1 _ _ _ _ _ q213 (@Cash.Proof.azr ℝ q4 q214)
   have q216 := Cash.Proof.both _ _ _ _ _ _ _ q51 q215 (@Cash.Proof.azl ℝ q4 q214)
   have q217 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q128) q138 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q124) q126 (@Cash.Proof.ajs ℝ q4 q211 q37) q216
   have q219 := @Cash.Proof.cLeaf ℝ q4 q209 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q220 := @Cash.Proof.cLeaf ℝ q4 q210 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q221 := Cash.Proof.both _ _ _ _ _ _ _ q219 q220 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q222 := Cash.Proof.both _ _ _ _ _ _ _ q64 q221 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25000, 102186⟩) (⟨0, 25000, 102186⟩) (@Cash.Proof.epsR ℝ q4 q36) rfl
   have q227 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 25000, 102186⟩) (⟨25000, 0, 102186⟩) (@Cash.Proof.epsR ℝ q4 q209) rfl
   have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25000, 102186⟩) (⟨0, 25000, 102186⟩) (@Cash.Proof.epsR ℝ q4 q210) rfl
   have q229 := Cash.Proof.mulL _ _ _ _ _ _ q227 q228 (@Cash.Proof.aj ℝ _ _ _)
   let q230 := Cash.Proof.leaf ⟨0, 25000, 102186⟩ q36
   have q231 := @Cash.Proof.aj ℝ q4 q230 (Cash.Proof.node (Cash.Proof.leaf ⟨25000, 0, 102186⟩ q209) (Cash.Proof.leaf ⟨0, 25000, 102186⟩ q210))
   let q234 := Cash.Proof.node q56 q144
   have q235 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 15)
   have q236 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q238 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 10) q237
   have q239 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 0⟩) (⟨1, 0, 9⟩) (⟨17, 0, 9⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q240 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 17) q238 q239
   have q241 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 17 10) q240) (@Cash.Proof.normAtom ℝ q4 t.b.a) q50
   have q242 := @Cash.Proof.cLeaf ℝ q4 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q243 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 t.b.b) q242
   have q244 := @Cash.Proof.ajs ℝ q4 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ q112)
   have q245 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q241 q243 q244) (And.right (And.right (And.right (span t))))
   have q246 := @Cash.Proof.cLeaf ℝ q4 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q247 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨17, 0, 9⟩) (⟨0, 17, 9⟩) rfl
   have q248 := Cash.Proof.both _ _ _ _ _ _ _ q246 q247 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q249 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨0, 17, 9⟩) (⟨17, 0, 9⟩) rfl
   have q250 := Cash.Proof.both _ _ _ _ _ _ _ q242 q249 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q251 := Cash.L.negD _ _ 6 q250 (Cash.L.negD _ _ 5 q248 (Cash.L.packD _ _ q245))
   have q252 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q112) q38 q132 Cash.Proof.z q38 q246 (@Cash.Proof.azl ℝ q4 q38)
   have q253 := Cash.Proof.left1 _ _ _ _ _ q143 (@Cash.Proof.azr ℝ q4 q56)
   have q254 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨17, 0, 9⟩) rfl) q61 (@Cash.L.topD ℝ _ _)
   have q256 := fun (q233 : Cash.L.D q234 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q38) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q132) q252 q253 _ _ 5 _ q254
     (Cash.L.refute _ _ q148) q251 q233 (@Eq.refl Bool true)
   have q257 := @Cash.L.unpackD ℝ q4 q234 Cash.Proof.Kind.ge (Cash.L.refute _ _ q256)
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25000, 0, 102186⟩) (⟨25000, 0, 102186⟩) (@Cash.Proof.epsR ℝ q4 q39) rfl
   have q259 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25000, 0, 102186⟩) (⟨0, 25000, 102186⟩) (@Cash.Proof.epsR ℝ q4 q141) (@Eq.refl Bool true)
   let q260 := Cash.Proof.leaf ⟨25000, 0, 102186⟩ q39
   have q261 := @Cash.Proof.aj ℝ q4 q260 (Cash.Proof.leaf ⟨0, 25000, 102186⟩ q141)
   have q262 := Cash.Proof.hmul _ _ _ _ _ q257 (@Cash.Proof.hpos ℝ q4 (⟨25000, 0, 102186⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q258 q259 q261)
   let q265 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q120) q214
   have q266 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q6 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q124) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q118) q158 (@Cash.Proof.aj ℝ _ _ q214) (@Cash.Proof.both ℝ _ _ _ _ q214 _ _ _
     (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q22 (@Cash.Proof.azl ℝ _ _)) q219 (@Cash.Proof.azr ℝ _ _))
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25000, 102186⟩) (⟨0, 25000, 102186⟩) (@Cash.Proof.epsR ℝ q4 q209) rfl
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25000, 102186⟩) (⟨0, 25000, 102186⟩) q14 rfl
   have q273 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 25000, 102186⟩) (⟨25000, 0, 102186⟩) (@Cash.Proof.epsR ℝ q4 q119) rfl
   let q274 := Cash.Proof.leaf ⟨25000, 0, 102186⟩ q119
   have q275 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 25000, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q274
   let q276 := Cash.Proof.leaf ⟨0, 25000, 102186⟩ q209
   have q277 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 25000, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q274) q276
   have q278 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q272 q273 q275) q271 q277
   have q279 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q9 rfl
   have q280 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q281 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q280 rfl
   have q282 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
   have q283 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨83333, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q284 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q42 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q279 q281 (Cash.Proof.left0 _ _ _ _ _ q282 q283) (@Eq.refl Bool true)
   have q285 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 0⟩) (⟨0, 83333, 0⟩) rfl
   have q286 := Cash.Proof.both _ _ _ _ _ _ _ q282 q285 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q287 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) q14 rfl
   have q288 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) q76 rfl
   have q289 := Cash.Proof.mulL _ _ _ _ _ _ q287 q288 (@Cash.Proof.aj ℝ _ _ _)
   have q290 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 193492⟩) rfl) q289 (Cash.L.negD _ _ 1 q286 (Cash.L.packD _ _ q284))
   have q291 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 193492⟩) (⟨83333, 0, 193492⟩) rfl
   have q292 := Cash.Proof.both _ _ _ _ _ _ _ q52 q291 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q293 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193492⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q292 q290)
   have q294 := @Cash.Proof.hpos ℝ q4 (⟨4837325000, 0, 8515549270⟩) rfl
   have q295 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4837325000, 0, 8515549270⟩) (⟨0, 4837325000, 8515549270⟩) q14 rfl
   have q296 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨4837325000, 0, 8515549270⟩) (⟨25000, 0, 102186⟩) q76 rfl
   have q297 := Cash.Proof.mulL _ _ _ _ _ _ q295 q296 (@Cash.Proof.aj ℝ _ _ _)
   have q298 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 25000, 102186⟩) (⟨0, 4837325000, 8515549270⟩) (⟨0, 6920650000, 8515549270⟩) rfl
   have q299 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 6920650000, 8515549270⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q274
   have q300 := @Cash.Proof.aj ℝ q4 q276 (Cash.Proof.leaf ⟨25000, 0, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q301 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6920650000, 8515549270⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q274) (Cash.Proof.node q276 (Cash.Proof.leaf
     ⟨25000, 0, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q302 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q298 q299) q300 q301
   let q305 := Cash.Proof.node q116 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q210) q144)
   have q310 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25000, 102186⟩) (⟨0, 25000, 102186⟩) (@Cash.Proof.epsR ℝ q4 q115) rfl
   have q311 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 25000, 102186⟩) (⟨25000, 0, 102186⟩) (@Cash.Proof.epsR ℝ q4 q210) rfl
   have q312 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 25000, 102186⟩) (⟨25000, 0, 102186⟩) (@Cash.Proof.epsR ℝ q4 q141) rfl
   let q313 := Cash.Proof.leaf ⟨25000, 0, 102186⟩ q210
   let q314 := Cash.Proof.leaf ⟨25000, 0, 102186⟩ q141
   have q315 := Cash.Proof.mulL _ _ _ _ _ _ q311 q312 (@Cash.Proof.aj ℝ q4 q313 q314)
   let q316 := Cash.Proof.leaf ⟨0, 25000, 102186⟩ q115
   have q317 := @Cash.Proof.aj ℝ q4 q316 (Cash.Proof.node q313 q314)
   have q320 := @Cash.Proof.aj ℝ q4 q230 (Cash.Proof.leaf ⟨0, 6920650000, 8515549270⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q321 := Cash.Proof.node q230 (Cash.Proof.leaf ⟨0, 6920650000, 8515549270⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q322 := Cash.Proof.node q316 q274
   have q323 := Cash.Proof.right0 _ _ _ _ _ q320 (@Cash.Proof.aj ℝ q4 q321 q322)
   have q324 := @Cash.Proof.cLeaf ℝ q4 q209 (⟨25000, 0, 102186⟩) (⟨0, 25000, 102186⟩) rfl
   have q325 := @Cash.Proof.cLeaf ℝ q4 q210 (⟨0, 25000, 102186⟩) (⟨25000, 0, 102186⟩) rfl
   have q326 := Cash.Proof.both _ _ _ _ _ _ _ q324 q325 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q327 := @Cash.Proof.cLeaf ℝ q4 q141 (⟨0, 25000, 102186⟩) (⟨25000, 0, 102186⟩) rfl
   have q328 := @Cash.Proof.aj ℝ q4 q260 (Cash.Proof.leaf ⟨25000, 0, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q329 := Cash.Proof.node q260 (Cash.Proof.leaf ⟨25000, 0, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q330 := Cash.Proof.both _ _ _ _ _ _ _ q328 q327 (@Cash.Proof.azr ℝ q4 q329)
   have q331 := Cash.Proof.both _ _ _ _ _ _ _ q326 q330 (@Cash.Proof.azl ℝ q4 q329)
   have q332 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q321 q322) q329
   have q334 := @Cash.Proof.cLeaf ℝ q4 q115 (⟨25000, 0, 102186⟩) (⟨0, 25000, 102186⟩) rfl
   have q335 := @Cash.Proof.cLeaf ℝ q4 q119 (⟨0, 25000, 102186⟩) (⟨25000, 0, 102186⟩) rfl
   have q336 := @Cash.Proof.both ℝ _ q193 q194 q316 q274 Cash.Proof.z Cash.Proof.z Cash.Proof.z q334 q335 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q337 := @Cash.Proof.cLeaf ℝ q4 q36 (⟨25000, 0, 102186⟩) (⟨0, 25000, 102186⟩) rfl
   have q338 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1594899271, 8515549270⟩) (⟨0, 6920650000, 8515549270⟩) (⟨0, 1, 0⟩) rfl
   have q339 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q340 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q341 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q337 q338 q339) q336 q340
   have q342 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨0, 25000, 102186⟩) (⟨25000, 0, 102186⟩) rfl
   have q343 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 25000, 102186⟩) (⟨25000, 0, 102186⟩) rfl
   have q344 := Cash.Proof.both _ _ _ _ _ _ _ q342 q343 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q345 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨25000, 0, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q346 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨25000, 0, 102186⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q347 := Cash.Proof.both _ _ _ _ _ _ _ q341 (Cash.Proof.left1 _ _ _ _ _ q344 q345) q346
   have q350 := fun (q1 : ¬q2 * t.b.b ≤ 2 * (q2 * t.b.a)) => have q163 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q162 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q170 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q167 q168 q169) (Cash.L.negD _ _ 1 q166 (Cash.L.packD _ _ q163)) :); have q177 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q174 q175 q176)
     (Cash.L.negD _ _ _ q173 q170) :); have q182 := (fun (q149 : Cash.L.D q114 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q114)
     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q118) q178 q180 _ _ _ _ q149 q156 q177 (@Cash.L.topD ℝ q4 q121) (@Eq.refl Bool true) :); have q184 := (fun (q127 : Cash.L.D q128 6) => Cash.L.Product.conflict _ _ _ q130 _ _ _ q127
     (Cash.L.refute _ _ q148) (Cash.L.refute _ _ q182) (@Eq.refl Bool true) :); have q186 := (fun (q123 : Cash.L.D q124 6) => Cash.L.Product.conflict _ _ _ q126 _ 1 _ (Cash.L.refute _ _ q184) (Cash.L.packD _ _ q62) q123 rfl :);
     have q187 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q122 (Cash.L.refute _ _ q186) :); have q189 := (fun (q111 : Cash.L.D q121 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q114) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q118) q178 q180 _ _ _ _ (@Cash.L.topD ℝ q4 q114) q187 q177 q111 (@Eq.refl Bool true) :);
     have q190 := (@Cash.L.unpackD ℝ q4 q121 Cash.Proof.Kind.gt (Cash.L.refute _ _ q189) :); have q196 := (Cash.Proof.hmul _ _ _ _ _ q190 (@Cash.Proof.hpos ℝ q4 (⟨25000, 0, 102186⟩) rfl) q195 :);
     have q197 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q110 q196 (@Cash.Proof.left0 ℝ _ _ q85 _ _ _ (@Cash.Proof.left1 ℝ _ _ q106 _ _ _ (@Cash.Proof.aj ℝ _ q106 _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ q85)) :); have q207 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q29 q30 q33) q197 q206 :); have q218 := (@Cash.L.weaken ℝ _ q124 1 3 rfl (Cash.L.refute _ _ q186) :);
     have q224 := (fun (q208 : Cash.L.D q212 3) => Cash.L.orClash _ _ _ _ q217 q218 (Cash.L.negD _ _ _ q222 q208) :); have q225 := (@Cash.L.unpackD ℝ q4 q212 Cash.Proof.Kind.eq (Cash.L.refute _ _ q224) :);
     have q232 := (Cash.Proof.heqMul _ _ _ q225 (Cash.Proof.mulL _ _ _ _ _ _ q226 q229 q231) :); have q263 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q232 q262 (@Cash.Proof.left1 ℝ _ q230 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ q230 _)) :); have q267 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q122 q218 :); have q269 := (fun (q264 : Cash.L.D q265 3) => Cash.L.orClash _ _ _ _ q266 q267 (@Cash.L.negD ℝ _ q265 _ 3
     (@Cash.Proof.both ℝ _ _ q214 _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q120 _ _ _ _ _ q52 q179 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q209 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q264) :);
     have q270 := (@Cash.L.unpackD ℝ q4 q265 Cash.Proof.Kind.eq (Cash.L.refute _ _ q269) :); have q303 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q270 q278) (Cash.Proof.hmul _ _ _ _ _ q293 q294 q297) q302 :);
     have q306 := (@Cash.L.weaken ℝ _ q114 1 3 rfl (Cash.L.refute _ _ q182) :); have q308 := (fun (q304 : Cash.L.D q305 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ q128 q132 q114 q211 _ q116 _ q305
     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q128) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q132) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q114) q130 (@Cash.Proof.aj ℝ _ q211 _) (@Cash.Proof.left1 ℝ _ q116 _ _ _ q116
     (@Cash.Proof.both ℝ _ _ q144 q211 _ _ _ _ q213 q143 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ q4 q116))) q306 q304 :); have q309 := (@Cash.L.unpackD ℝ q4 q305 Cash.Proof.Kind.eq (Cash.L.refute _ _ q308) :);
     have q318 := (Cash.Proof.heqMul _ _ _ q309 (Cash.Proof.mulL _ _ _ _ _ _ q310 q315 q317) :); have q319 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q303 q318 (@Cash.Proof.both ℝ _ _ _ q316 _ _ _ _
     (@Cash.Proof.left1 ℝ _ _ q274 q316 _ _ (@Cash.Proof.ajs ℝ _ q274 q316) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ q276 _ q313 q314 _ _ _ (@Cash.Proof.aj ℝ _ q276 q313) (@Cash.Proof.aj ℝ _ _ q314) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _)) :); have q333 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q263 q319 (Cash.Proof.both _ _ _ _ _ _ _ q323 q331 q332) :);
     have q348 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q207 q333 q347 :); have q349 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q348 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q52 (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q349 :)
   exact Classical.byContradiction q350)

theorem payment : t.a * (t.m * t.high.mu) = t.q := by rw [q_eq,p,high_mu]; ring

/-- Same band, unit-order wing. -/
def low : Wing :=
  ⟨t.b,1,1,t.a,⟨by decide,⟨0,rfl⟩,le_rfl,by decide,t.scale.freq⟩,t.fit⟩

theorem low_p : t.low.p = t.p := rfl
theorem low_q : t.low.q = t.p := by rw [q_eq,low_p]; simp [low]
theorem low_high : t.low.high = t.b := by simp [high,low]

end Wing

/-- Linear band expansion in price-width units. -/
structure Kite where
  base : Wing
  left : base.b.a = base.a
  short : base.b.b ≤ (3/2) * base.a
  r : ℝ
  small : 0 < r ∧ r ≤ base.p / 10000

variable (k : Kite)

theorem Kite.price : k.base.p ≤ 1 := by
  rw [Wing.p, Band.mu, k.left]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := k.base.a
   let q3 := q2⁻¹
   let q4 := k.base.b.b
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q7 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q9 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q11 := Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps
   let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   let q13 := Cash.Proof.node q10 q12
   let q14 := Cash.Proof.pre (Cash.L.Lg q13) 1 Cash.Proof.eps
   let q15 := Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
   have q16 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 (log q3))
   have q18 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q9)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   have q20 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q11)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q20 rfl
   let q22 := Cash.Proof.pre q2 1 q9
   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   let q24 := Cash.Proof.pre q2 1 q11
   let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
   have q26 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.ajs ℝ q6 q23 q25)
   have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (And.left (span k.base))
   have q29 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
   have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ _ _ q12 (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl)) (@Cash.Proof.aj ℝ q6 q10 q12)
   have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q30 q26
   have q32 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q32
   have q34 := Cash.Proof.normSub _ _ _ _ _ q31 q33 (@Cash.Proof.left0 ℝ _ q25 q23 _ _ _ (@Cash.Proof.ajs ℝ _ q25 _) (@Cash.Proof.aj ℝ _ _ q23))
   have q36 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q38 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q40 := Cash.Proof.both _ _ _ _ _ _ _ q39 q36 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q41 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q42 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := Cash.Proof.both _ _ _ _ _ _ _ q32 q42 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q43 q41 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q48 := Cash.Proof.both _ _ _ _ _ _ _ q42 q41 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q51 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q4))
   let q59 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q60 := @Cash.Proof.cLeaf ℝ q6 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q60
   have q62 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
   have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q61 q62
   let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   have q67 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (Band.pos k.base.b)
   let q68 := Cash.Proof.pre k.base.b.a 1 Cash.Proof.eps
   have q69 := @Cash.Proof.cLeaf ℝ q6 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 k.base.b.a) q69
   have q71 := @Cash.Proof.aj ℝ q6 q66 (Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
   have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q70 q71
   have q73 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q72 (Band.lt k.base.b)
   have q74 := @Cash.Proof.cLeaf ℝ q6 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q75 := Cash.Proof.both _ _ _ _ _ _ _ q60 q74 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   let q77 := log q4
   have q78 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 q77)
   have q79 := @Cash.Proof.cLeaf ℝ q6 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) q76 q66 Cash.Proof.z q76 q79 (@Cash.Proof.azl ℝ q6 q76)
   have q81 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q77 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q76) 1 Cash.Proof.eps)
   have q83 := Cash.Proof.left1 _ _ _ _ _ q81 (@Cash.Proof.azr ℝ q6 q82)
   have q84 := @Cash.L.topD ℝ q6 (Cash.Proof.node q82 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q77 1 Cash.Proof.eps)))
   have q86 := fun (q65 : Cash.L.D q66 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q76) q78 q80 q83 1 _ 2 _ (Cash.L.packD _ _ q67) q65 (Cash.L.negD _ _ 1 q75 (Cash.L.packD _ _ q73)) q84
     (@Eq.refl Bool true)
   have q88 := fun (q58 : q4 ≤ 0) => have q64 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 q58 :); have q87 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q64) (Cash.L.negD _ _ _ q60 (Cash.L.refute _ _ q86)) :); (Cash.L.botD _ q87 :)
   have q89 := fun (q52 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) 6) => have q57 := (fun (q54 : 0 < q4⁻¹) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q4 q4 _ _
     (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q54 :);
     have q56 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q55) q52 :); (Cash.L.botD _ q56 :) :); (Or.elim (And.left q53) q57 q88 :)
   have q90 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q92 := Cash.Proof.left0 _ _ _ _ _ q90 (@Cash.Proof.azl ℝ q6 q91)
   have q93 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := @Cash.Proof.cLeaf ℝ q6 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q95 := Cash.Proof.both _ _ _ _ _ _ _ q93 q94 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q99 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
   have q100 := @Cash.Proof.cLeaf ℝ q6 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q2)) q100
   have q102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3)) q93
   have q103 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q99) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q104 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q101 q102 q103) (And.right (And.right (Cash.L.Rules.inv q2)))
   have q105 := @Cash.Proof.cLeaf ℝ q6 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q106 := Cash.Proof.both _ _ _ _ _ _ _ q90 q105 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
   have q108 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q8 q107) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q106 (Cash.L.packD _ _ q104))
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q99) rfl
   have q111 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ _ _ _)
   let q113 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node q25 q23)) 1 Cash.Proof.eps
   let q114 := Cash.Proof.leaf ⟨1, 0, 0⟩ q113
   let q119 := Cash.Proof.node q91 (Cash.Proof.node q107 (Cash.Proof.leaf ⟨0, 1, 0⟩ q113))
   have q120 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q2 _ q107 (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 (log q2))) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q13) (@Cash.L.linkAtom ℝ _ _ _) q26
     (@Cash.Proof.ajs ℝ q6 q107 q91) (@Cash.Proof.both ℝ _ _ _ q91 q107 _ q114 q114 q94 (@Cash.Proof.left0 ℝ _ _ q114 q107 _ q114 q105 (@Cash.Proof.azl ℝ _ q114)) (@Cash.Proof.azl ℝ _ q114))
   have q121 := @Cash.Proof.cLeaf ℝ q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q122 := @Cash.Proof.cLeaf ℝ q6 q113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q123 := Cash.Proof.both _ _ _ _ _ _ _ q100 q122 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q121 q123 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q131 := fun (q1 : ¬q2 * (q3 - q4⁻¹) ≤ 1) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q45 := (Cash.L.negD _ _ 2 q44 (Cash.L.negD _ _ 1 q40 (Cash.L.packD _ _ q35)) :);
     have q47 := (fun (q28 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw)
     (@Cash.Proof.left0 ℝ _ _ q23 _ q25 _ (@Cash.Proof.left0 ℝ _ _ q25 _ _ q25 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q25)) (@Cash.Proof.aj ℝ _ q25 q23)) (@Cash.Proof.azr ℝ _ _) 6 1 1 _ (@Cash.L.negD ℝ _ _ _ 5
     (@Cash.Proof.both ℝ _ _ _ q25 q23 _ _ _ (@Cash.Proof.cLeaf ℝ _ q24 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q22 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) q28) q29 q45 (@Cash.L.topD ℝ _ _) rfl :); have q50 := (fun (q17 : Cash.L.D q13 6) =>
     Cash.L.Product.conflict _ _ _ q26 1 _ 1 (Cash.L.packD _ _ q27) q17 (Cash.L.negD _ _ _ q48 (Cash.L.refute _ _ q47)) rfl :); have q97 := (fun (q5 : Cash.L.D q15 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q13) q16 (@Cash.Proof.ajs ℝ q6 q12 q10) q92 _ _ 2 5 (Cash.L.refute _ _ q50) (@Cash.L.topD ℝ q6 q10) (Cash.L.negD _ _ _ q51 (Cash.L.refute _ _ q89)) (Cash.L.negD _ _ _ q95 q5)
     (@Eq.refl Bool true) :); have q98 := (@Cash.L.unpackD ℝ q6 q15 Cash.Proof.Kind.gt (Cash.L.refute _ _ q97) :); have q116 := (fun (q112 : Cash.L.D q114 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _)
     (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ q23 _ q25 _ (@Cash.Proof.left0 ℝ _ _ q25 _ _ q25 q37 (@Cash.Proof.azl ℝ _ q25)) (@Cash.Proof.aj ℝ _ q25 q23)) (@Cash.Proof.azr ℝ q6 q114) 7 1 1 _
     (@Cash.L.negD ℝ _ _ _ 7 q48 (@Cash.L.topD ℝ _ _)) q29 q45 q112 rfl :); have q117 := (@Cash.L.unpackD ℝ q6 q114 Cash.Proof.Kind.gt (Cash.L.refute _ _ q116) :); have q126 := (fun (q118 : Cash.L.D q119 3) => Cash.L.orClash _ _ _ _ q120
     (@Cash.L.negD ℝ _ _ _ 3 q48 (@Cash.L.weaken ℝ _ _ 2 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q47))) (Cash.L.negD _ _ _ q124 q118) :); have q127 := (@Cash.L.unpackD ℝ q6 q119 Cash.Proof.Kind.eq (Cash.L.refute _ _ q126) :);
     have q128 := (Cash.Proof.hadd _ _ _ _ _ q117 q127 (@Cash.Proof.right1 ℝ _ q91 _ q114 q107 _ (@Cash.Proof.right1 ℝ _ q107 _ q114 _ q107 (@Cash.Proof.cLeaf ℝ _ q113 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q107))
     (@Cash.Proof.aj ℝ _ q91 q107)) :); have q129 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q108 q111) q128 (@Cash.Proof.left1 ℝ _ _ _ _ q91 _ (@Cash.Proof.right1 ℝ _ q91 q107 _ _ q91 q105
     (@Cash.Proof.azr ℝ _ q91)) (@Cash.Proof.aj ℝ _ _ q91)) :); have q130 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q98 q129 q95 :); (Cash.Proof.hfalse q130 :)
   exact Classical.byContradiction q131)

theorem spread : 0 < k.r ∧ k.r ≤ k.base.p / 10000 ∧ k.base.p ≤ 1 :=
  ⟨k.small.1,k.small.2,k.price⟩

namespace Kite

def drift (u : ℝ) := k.base.a * (k.r * min (max u 0) 2)

set_option maxHeartbeats 4000000 in
theorem slow (u) : 0 ≤ k.drift u ∧ k.drift u ≤ k.base.a / 1000 := by
  have h : 0 ≤ min (max u 0) 2 ∧ min (max u 0) 2 ≤ 2 := by
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        let q2 := max u 0
                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have q5 := And.left (And.right (@Cash.Rules.max_rule ℝ q4 u 0))
                        have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                          (@Cash.Proof.azr ℝ _ _)) q5
                        have q8 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (min q2 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (min q2 2)) q8
                        have q10 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (min q2 2) 1 Cash.Proof.eps))
                        have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q9 q10
                        have q13 := fun (q7 : min q2 2 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q7
                        have q16 := fun (q14 : min q2 2 = 2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) q9 (@Cash.Proof.aj ℝ _ _ _)) q14
                        have q17 := And.right (And.right (@Cash.Rules.min_rule ℝ q4 q2 2))
                        have q19 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                        have q20 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (min q2 2) 1 Cash.Proof.eps)
                        have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q20 (@Eq.refl Bool true)
                        have q22 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (min q2 2) 1 Cash.Proof.eps))
                        have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q20 rfl
                        have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                        have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q20 rfl
                        have q30 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (min q2 2) 1 Cash.Proof.eps))
                        have q34 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                        have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                        have q36 := Cash.Proof.mulL _ _ _ _ _ _ q35 q21 (@Cash.Proof.aj ℝ _ _ _)
                        have q39 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q41 := fun (q1 : ¬0 ≤ min q2 2) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normZero ℝ _) q9 (@Cash.Proof.azl ℝ _ _))
                          (Cash.Proof.negLE _ _ _ q1) :); have q26 := (Cash.Proof.hmul _ _ _ _ _ q24 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q25 :); have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q4
                          (⟨1, 0, 0⟩) rfl) q26 (@Cash.Proof.aj ℝ _ _ _) :); have q31 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q27 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q28 q29 q30) :); have q33 := (fun
                          (q18 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (min q2 2) 1 Cash.Proof.eps)))) =>
                          have q23 := (Cash.Proof.heqMul _ _ _ q18 (Cash.Proof.mulL _ _ _ _ _ _ q19 q21 q22) :); have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q31 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                          (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q8 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q32 :) :); have q37 := (Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp q13 q16 q17) q33) q36 :);
                          have q38 := (Cash.Proof.hadd _ _ _ _ _ q37 q24 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q8 (@Cash.Proof.azr ℝ _ _)) :); have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q38 q39 :); (Cash.Proof.hfalse q40 :)
                        exact Classical.byContradiction q41)
                     | (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have q4 := And.right (@Cash.Rules.min_rule ℝ q3 (max u 0) 2)
                        have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (min (max u 0) 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (min (max u 0) 2)) q5
                        have q7 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (min (max u 0) 2) 1 Cash.Proof.eps))
                        have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) q6 q7
                        have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (And.left q4)
                        have q10 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q10
                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (min (max u 0) 2)) q11 (@Cash.Proof.ajs ℝ _ _ _)
                        have q15 := fun (q1 : ¬min (max u 0) 2 ≤ 2) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.Proof.hadd _ _ _ _ _ q9 q13
                          (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q14 :)
                        exact Classical.byContradiction q15))
  unfold drift; generalize min (max u 0) 2 = y at *
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                        (@Cash.Proof.azr ℝ _ _)) (And.left (span k.base))
                      have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps)
                      have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.r _ _ _ 1 q5) rfl
                      have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.r 1 Cash.Proof.eps))
                      have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 k.r) q7 q8
                      have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (And.left (spread k))
                      have q11 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                      have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q7 q11
                      have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left h)
                      have q15 := fun (q4 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.r 1 (Cash.Proof.pre y 1 Cash.Proof.eps))) 2) => Cash.L.Product.conflict _ _ _ q6 1 5 _ (Cash.L.packD _ _ q10) (Cash.L.packD _ _ q13) q4 rfl
                      have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 k.r) (@Cash.Proof.normAtom ℝ q2 y) q6
                      have q17 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre k.r 1 (Cash.Proof.pre y 1 Cash.Proof.eps))
                      have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.base.a _ _ _ 1 q17) rfl
                      have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 k.base.a) q16 q18
                      have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.base.a 1 (Cash.Proof.pre k.r 1 (Cash.Proof.pre y 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q19 q20) (@Cash.Proof.azl ℝ _ _)
                      have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.base.a 1 (Cash.Proof.pre k.r 1 (Cash.Proof.pre y 1 Cash.Proof.eps))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q25 := fun (q1 : ¬0 ≤ k.base.a * (k.r * y)) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Cash.Proof.negLE _ _ _ q1) :);
                        (Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 1 _ 2 (Cash.L.packD _ _ q3) (Cash.L.refute _ _ q15) (Cash.L.negD _ _ 1 q23
                           (Cash.L.packD _ _ q22)) rfl :)
                      exact Classical.byContradiction q25)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := k.base.a
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                      let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let q6 := Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps
                      let q7 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)) 1 Cash.Proof.eps
                      let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                      have q9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                        (@Cash.Proof.azr ℝ _ _)) (And.left (Protocols.price k.base))
                      have q10 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                      have q11 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p k.base)) q11
                      have q13 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                      have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q12 q13
                      have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (And.right (And.right (spread k)))
                      have q16 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q17 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q20 := fun (q4 : Cash.L.D q8 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                        (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q5 q8) 1 _ 6 _ (Cash.L.packD _ _ q9) q10 (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q15)) q4 rfl
                      have q21 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q22 := @Cash.L.unpackD ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q21 (Cash.L.refute _ _ q20))
                      let q24 := Cash.Proof.pre y 1 Cash.Proof.eps
                      let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                      let q26 := Cash.Proof.pre (Cash.L.Lg q25) 1 Cash.Proof.eps
                      let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                      have q28 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                      have q29 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q30 := Cash.Proof.left0 _ _ _ _ _ q29 (@Cash.Proof.azl ℝ q5 q25)
                      have q32 := Cash.Proof.preL k.r _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q24)
                      have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                      have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      let q35 := Cash.Proof.pre k.r 1 Cash.Proof.eps
                      let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                      have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 k.r) q34 (@Cash.Proof.azr ℝ q5 q36)
                      have q38 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q37 (And.left (spread k))
                      let q40 := Cash.Proof.pre k.r 1 q24
                      let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                      have q42 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q43 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                      have q44 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q28 q28 (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)
                        (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q28 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q42 q43
                      have q45 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q46 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                      have q47 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q48 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                      have q49 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q46 (@Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q47 q48
                      have q50 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                        (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q51 := Cash.L.assemble _ _ _ _ _ _ q44 q49 (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨125, 0, 0⟩) rfl) q45 q50
                      have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q53 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                      have q54 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                      have q55 := Cash.Proof.both _ _ _ _ _ _ _ q53 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q56 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q51 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 999⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨1000, 0, 0⟩) rfl) q52 q55
                      have q57 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                      have q58 := Cash.Proof.left0 _ _ _ _ _ q57 (@Cash.Proof.azl ℝ q5 q41)
                      have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q60 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                      have q61 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 999⟩) rfl) q59 q60
                      let q63 := Cash.Proof.pre q2 1 Cash.Proof.eps
                      have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q63) rfl
                      have q65 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q40)
                      have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000, 0⟩) q65 rfl
                      let q67 := Cash.Proof.pre q2 1 q40
                      let q68 := Cash.Proof.leaf ⟨0, 1000, 0⟩ q67
                      have q69 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) q68
                      have q70 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) q34 (@Cash.Proof.azr ℝ _ _)) (And.left (span k.base))
                      have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 k.r) (@Cash.Proof.normAtom ℝ q5 y) q33
                      have q72 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q40)
                      have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                      have q74 := @Cash.Proof.normMul ℝ _ q2 (k.r * y) (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) q41 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67) (@Cash.Proof.normAtom ℝ q5 q2) q71 q73
                      have q75 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q76 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 1000) q75
                      have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                      have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q76 q77
                      have q79 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
                      have q80 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 1000) q78) q79
                      have q81 := Cash.Proof.normSub _ _ _ _ _ q74 q80 (@Cash.Proof.aj ℝ _ _ _)
                      have q83 := @Cash.Proof.cLeaf ℝ q5 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q84 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                      have q85 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q67) (Cash.Proof.leaf ⟨0, 1, 999⟩ q63) (Cash.Proof.leaf ⟨0, 1, 0⟩ q67) (Cash.Proof.leaf ⟨1, 0, 999⟩ q63) Cash.Proof.z Cash.Proof.z Cash.Proof.z q83 q84
                        (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) (@Cash.Proof.epsR ℝ q5 q67) (@Eq.refl Bool true)
                      have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                      have q88 := @Cash.Proof.aj ℝ q5 q68 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63)
                      have q92 := @Cash.Proof.cLeaf ℝ q5 q40 (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                      have q93 := Cash.Proof.both _ _ _ _ _ _ _ q16 q92 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q95 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q40) rfl
                      have q96 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 999⟩ Cash.Proof.eps) q41
                      have q98 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                      have q99 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                      have q100 := Cash.Proof.both _ _ _ _ _ _ _ q98 q99 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      let q101 := Cash.Proof.pre (Cash.L.Lg q41) 1 Cash.Proof.eps
                      let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
                      have q103 := Cash.Proof.left1 _ _ _ _ _ q100 (@Cash.Proof.azr ℝ q5 q102)
                      let q104 := Cash.Proof.node q102 (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre
                        (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                      have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q110 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q109 q10
                      have q111 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q112 := Cash.Proof.both _ _ _ _ _ _ _ q16 q111 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q113 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q114 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 y) q113
                      have q115 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                      have q116 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) q114 q115
                      have q117 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q116 (And.right h)
                      have q118 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
                      have q120 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q24)
                      have q121 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q118 q119 q120) (Cash.L.packD _ _ q117)
                      have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
                      have q124 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q25
                      have q125 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q122 q123 q124) (Cash.L.negD _ _ _ q112 q121)
                      have q128 := @Cash.Proof.cLeaf ℝ q5 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q129 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q130 := Cash.Proof.both _ _ _ _ _ _ _ q128 q129 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                      have q137 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                      have q138 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                      have q139 := Cash.L.log2Upper _ _ q28 (Cash.Proof.left1 _ _ _ _ _ q129 q138)
                      have q140 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q141 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q141 rfl
                      have q143 := Cash.Proof.mulL _ _ _ _ _ _ q140 q142 (@Cash.Proof.aj ℝ _ _ _)
                      have q144 := Cash.L.posScaleD _ _ _ 1 q137 q143 (Cash.L.packD _ _ q139)
                      have q145 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q144
                      have q146 := @Cash.Proof.hpos ℝ q5 (⟨464821481065335343653, 0, 4166649999999⟩) rfl
                      have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨464821481065335343653, 0, 4166649999999⟩) (⟨464821481065335343653, 0, 4166649999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨464821481065335343653, 0, 4166649999999⟩) (⟨0, 13411912729974, 83332⟩) q141 rfl
                      have q149 := Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@Cash.Proof.aj ℝ _ _ _)
                      have q150 := @Cash.Proof.ajs ℝ q5 q102 (Cash.Proof.leaf ⟨464821481065335343653, 0, 4166649999999⟩ Cash.Proof.eps)
                      have q151 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 13411912729974, 83332⟩) (⟨0, 13411912479975, 83332⟩) rfl
                      have q152 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 13411912479975, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre
                        (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q153 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨464821481065335343653, 0, 4166649999999⟩ Cash.Proof.eps) q102) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 13411912479975, 83332⟩ (Cash.Proof.pre (Cash.L.Lg
                        (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                      have q154 := Cash.Proof.both _ _ _ _ _ _ _ q150 (Cash.Proof.left0 _ _ _ _ _ q151 q152) q153
                      let q157 := Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps
                      let q158 := Cash.Proof.leaf ⟨0, 1, 0⟩ q157
                      let q159 := Cash.Proof.node (Cash.Proof.node q102 q131) q158
                      have q160 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q36) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q25) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q41) q33
                        (@Cash.Proof.ajs ℝ _ _ q27) (@Cash.Proof.both ℝ _ _ q158 q27 _ q102 _ q102 (@Cash.Proof.left1 ℝ _ q102 q131 q27 _ q102 (@Cash.Proof.cLeaf ℝ _ q26 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q5 q102))
                        (@Cash.Proof.cLeaf ℝ _ q157 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q5 q102))
                      have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q157) (@Eq.refl Bool true)
                      have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q101) (@Eq.refl Bool true)
                      have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q26) rfl
                      let q167 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
                      have q168 := Cash.Proof.mulL _ _ _ _ _ _ q165 q166 (@Cash.Proof.aj ℝ q5 q167 q27)
                      let q169 := Cash.Proof.leaf ⟨1, 0, 0⟩ q157
                      have q170 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q167 q27) q169
                      have q172 := @Cash.Proof.cLeaf ℝ q5 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q173 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨464821481065335343653, 0, 4166649999999⟩ Cash.Proof.eps)
                      have q174 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨464821481065335343653, 0, 4166649999999⟩ Cash.Proof.eps) q27
                      have q175 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q172 q173) q174
                      have q176 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 13411912479975, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3, 0, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q169
                      have q177 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨464821481065335343653, 0, 4166649999999⟩ Cash.Proof.eps) q27) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 13411912479975, 83332⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q169)
                      have q179 := @Cash.Proof.cLeaf ℝ q5 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q180 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 13411912479975, 83332⟩) (⟨0, 13411912396642, 83332⟩) rfl
                      have q181 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 13411912396642, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre
                        (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q182 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 13411912396642, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3, 0, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q169
                      have q183 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q180 q181) q182
                      have q184 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨464821481065335343653, 0, 4166649999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 13411912396642, 83332⟩ (Cash.Proof.pre (Cash.L.Lg
                        (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q169)
                      have q185 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q179 q173) q183 q184
                      let q188 := Cash.Proof.leaf ⟨1, 0, 9999⟩ q6
                      let q189 := Cash.Proof.pre (Cash.L.Lg q188) 1 Cash.Proof.eps
                      let q190 := Cash.Proof.leaf ⟨0, 1, 0⟩ q189
                      let q191 := Cash.Proof.node q8 (Cash.Proof.node q190 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                      have q192 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨625, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q193 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q194 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                      have q195 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q196 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q197 := Cash.L.assemble _ _ _ _ _ _ q28 q28 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q195 q196
                      have q198 := Cash.L.assemble _ _ _ _ _ _ q197 q197 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q193 q194
                      have q199 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (⟨625, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q200 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                      have q201 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q202 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q203 := Cash.L.assemble _ _ _ _ _ _ q46 q46 (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q201 q202
                      have q204 := Cash.L.assemble _ _ _ _ _ _ q203 q203 (@Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl) q199 q200
                      have q205 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                        (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q206 := Cash.L.assemble _ _ _ _ _ _ q198 q204 (@Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨625, 0, 0⟩) rfl) q192 q205
                      have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q208 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                      have q209 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                      have q210 := Cash.Proof.both _ _ _ _ _ _ _ q208 q209 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q211 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q206 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨10000, 0, 0⟩) rfl) q207 q210
                      have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                      have q213 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q214 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                      have q215 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                      have q216 := Cash.Proof.both _ _ _ _ _ _ _ q214 q215 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      let q217 := Cash.Proof.leaf ⟨1, 0, 0⟩ q189
                      have q218 := Cash.Proof.left1 _ _ _ _ _ q216 (@Cash.Proof.azr ℝ q5 q217)
                      have q219 := Cash.Proof.both _ _ _ _ _ _ _ q213 q218 (@Cash.Proof.azl ℝ q5 q217)
                      have q220 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) q211 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q188) q212 (@Cash.Proof.aj ℝ _ q8 _) q219
                      have q221 := @Cash.Proof.cLeaf ℝ q5 q189 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q222 := Cash.Proof.both _ _ _ _ _ _ _ q221 q210 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q223 := Cash.Proof.both _ _ _ _ _ _ _ q21 q222 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q225 := fun (q187 : Cash.L.D q191 3) => Cash.L.orClash _ _ _ _ q220 (@Cash.L.posScaleD ℝ _ _ q188 _ 3 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) q212 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true)
                        (Cash.L.packD _ _ q9))) (Cash.L.negD _ _ _ q223 q187)
                      have q226 := @Cash.L.unpackD ℝ q5 q191 Cash.Proof.Kind.eq (Cash.L.refute _ _ q225)
                      have q227 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                      have q228 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                      have q229 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q230 := Cash.L.log2Lower _ _ q28 (Cash.Proof.left0 _ _ _ _ _ q228 q229)
                      have q231 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q232 := Cash.Proof.both _ _ _ _ _ _ _ q228 q231 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q233 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q234 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q141 rfl
                      have q235 := Cash.Proof.mulL _ _ _ _ _ _ q233 q234 (@Cash.Proof.aj ℝ _ _ _)
                      have q236 := Cash.L.posScaleD _ _ _ 2 q227 q235 (Cash.L.negD _ _ 1 q232 (Cash.L.packD _ _ q230))
                      have q237 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                      have q238 := Cash.Proof.both _ _ _ _ _ _ _ q16 q237 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q239 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q238 q236)
                      have q240 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨464821481065335343653, 0, 4166649999999⟩) (⟨0, 464821481065335343653, 4166649999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q241 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨464821481065335343653, 0, 4166649999999⟩) (⟨13411912923467, 0, 83332⟩) q141 rfl
                      have q242 := Cash.Proof.mulL _ _ _ _ _ _ q240 q241 (@Cash.Proof.aj ℝ _ _ _)
                      have q243 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q244 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q243 rfl
                      have q245 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q246 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q245 rfl
                      have q247 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                      have q248 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q249 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q28 q46 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q244 q246 (Cash.Proof.left0 _ _ _ _ _ q247 q248) (@Eq.refl Bool true)
                      have q250 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 0⟩) (⟨0, 83333, 0⟩) rfl
                      have q251 := Cash.Proof.both _ _ _ _ _ _ _ q247 q250 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q252 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) q141 rfl
                      have q253 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q254 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) q253 rfl
                      have q255 := Cash.Proof.mulL _ _ _ _ _ _ q252 q254 (@Cash.Proof.aj ℝ _ _ _)
                      have q256 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 193492⟩) rfl) q255 (Cash.L.negD _ _ 1 q251 (Cash.L.packD _ _ q249))
                      have q257 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 193492⟩) (⟨83333, 0, 193492⟩) rfl
                      have q258 := Cash.Proof.both _ _ _ _ _ _ _ q231 q257 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q259 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193492⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q258 q256)
                      have q260 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨193493, 0, 83332⟩) (⟨0, 193493, 83332⟩) q141 rfl
                      have q261 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨193493, 0, 83332⟩) (⟨1, 0, 0⟩) q253 rfl
                      have q262 := Cash.Proof.mulL _ _ _ _ _ _ q260 q261 (@Cash.Proof.aj ℝ _ _ _)
                      have q263 := Cash.Proof.hmul _ _ _ _ _ q259 (@Cash.Proof.hpos ℝ q5 (⟨193493, 0, 83332⟩) rfl) q262
                      have q264 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨13411912923467, 0, 83332⟩) (⟨0, 193493, 83332⟩) (⟨13411912729974, 0, 83332⟩) rfl
                      have q265 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨13411912729974, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                        (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q266 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 464821481065335343653, 4166649999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨13411912729974, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                      have q267 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q264 q265) q266
                      have q268 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q239 q146 q242) q263 q267
                      have q269 := @Cash.Proof.ajs ℝ q5 q8 (Cash.Proof.leaf ⟨0, 464821481065335343653, 4166649999999⟩ Cash.Proof.eps)
                      have q270 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨13411912729974, 0, 83332⟩) (⟨13411912396642, 0, 83332⟩) rfl
                      have q271 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                      have q272 := Cash.Proof.both _ _ _ _ _ _ _ q270 q271 (@Cash.Proof.aj ℝ _ _ _)
                      have q273 := @Cash.Proof.aj ℝ q5 q190 (Cash.Proof.node (Cash.Proof.leaf ⟨13411912396642, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                      let q274 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 464821481065335343653, 4166649999999⟩ Cash.Proof.eps) q8
                      have q275 := @Cash.Proof.aj ℝ q5 q274 (Cash.Proof.node q190 (Cash.Proof.node (Cash.Proof.leaf ⟨13411912396642, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                        (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                      have q276 := Cash.Proof.both _ _ _ _ _ _ _ q269 (Cash.Proof.left1 _ _ _ _ _ q272 q273) q275
                      have q277 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q226 q268 q276
                      let q279 := Cash.Proof.node q217 q158
                      have q280 := @Cash.Proof.cLeaf ℝ q5 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q281 := @Cash.Proof.left1 ℝ _ q188 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) q36 Cash.Proof.z q188 q280 (@Cash.Proof.azr ℝ q5 q188)
                      have q282 := @Cash.Proof.cLeaf ℝ q5 q157 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q283 := @Cash.Proof.left1 ℝ _ q217 q158 q169 Cash.Proof.z q217 q282 (@Cash.Proof.azr ℝ q5 q217)
                      have q284 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                      have q285 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                      have q286 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 10000) q285
                      have q287 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Wing.p k.base)) q286 q212
                      have q288 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (Wing.p k.base) 10000) q287
                      have q289 := @Cash.Proof.cLeaf ℝ q5 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q290 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 k.r) q289
                      have q291 := @Cash.Proof.aj ℝ q5 q188 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
                      have q292 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q288 q290 q291) (And.left (And.right (spread k)))
                      have q293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                      have q294 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q5 q35) rfl
                      have q295 := Cash.Proof.mulL _ _ _ _ _ _ q293 q294 (@Cash.Proof.aj ℝ _ _ _)
                      have q296 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q5 (⟨10000, 0, 0⟩) rfl) q295 (Cash.L.packD _ _ q292)
                      have q297 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q35) rfl
                      have q298 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q212 q297 q291) q296
                      have q299 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) q212 (@Cash.L.topD ℝ _ _)
                      have q301 := fun (q278 : Cash.L.D q279 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q188) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q36) q281 q283 _ 1 _ _ q299
                        (Cash.L.packD _ _ q38) q298 q278 (@Eq.refl Bool true)
                      have q302 := @Cash.L.unpackD ℝ q5 q279 Cash.Proof.Kind.ge (Cash.L.refute _ _ q301)
                      have q303 := @Cash.Proof.azl ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨13411912396642, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                      have q304 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨13411912396642, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3, 0⟩
                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q158
                      have q305 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q221 q303) q304
                      have q306 := @Cash.Proof.aj ℝ q5 q274 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨13411912396642, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                        (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q158)
                      have q307 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q277 q302 (Cash.Proof.left1 _ _ _ _ _ q305 q306)
                      have q308 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨464821481065335343653, 0, 4166649999999⟩) (⟨0, 464821481065335343653, 4166649999999⟩) rfl
                      have q309 := Cash.Proof.right0 _ _ _ _ _ q308 (@Cash.Proof.azl ℝ q5 q8)
                      have q310 := @Cash.Proof.cLeaf ℝ q5 q157 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q311 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 13411912396642, 83332⟩) (⟨13411912396642, 0, 83332⟩) rfl
                      have q312 := Cash.Proof.both _ _ _ _ _ _ _ q311 q99 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q313 := Cash.Proof.both _ _ _ _ _ _ _ q312 q310 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                      have q314 := Cash.Proof.both _ _ _ _ _ _ _ q309 q313 (@Cash.Proof.azr ℝ q5 q8)
                      have q317 := fun (q1 : ¬q2 * (k.r * y) ≤ q2 / 1000) => have q82 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q81 (Cash.Proof.negLE _ _ _ q1) :); have q89 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5
                        (⟨1000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q86 q87 q88) (Cash.L.negD _ _ 1 q85 (Cash.L.packD _ _ q82)) :); have q91 := (fun (q62 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                        (Cash.Proof.leaf ⟨0, 1000, 0⟩ q40)) 5) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q64 q66 q69) _ 1 _ q62 (Cash.L.packD _ _ q70) q89 rfl :); have q97 := (Cash.L.posScaleD _ _ _ 1
                        (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q94 q95 q96) (Cash.L.negD _ _ _ q93 (Cash.L.refute _ _ q91)) :); have q106 := (fun (q39 : Cash.L.D q41 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                        (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q41) q56 q58 q103 _ _ _ _ q39 q61 q97 (@Cash.L.topD ℝ q5 q104) (@Eq.refl Bool true) :); have q108 := (fun (q31 : Cash.L.D q25 6) => Cash.L.Product.conflict _ _ _ q33 1 _ _
                        (Cash.L.packD _ _ q38) q31 (Cash.L.refute _ _ q106) rfl :); have q127 := (fun (q23 : Cash.L.D (Cash.Proof.node q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q25) q28 q30 (@Cash.Proof.left1 ℝ _ q27 _ _ _ q27
                        (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q27)) _ _ _ _ (Cash.L.refute _ _ q108) q110 q125 q23 rfl :); have q132 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node q131 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                        (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q130 (Cash.L.refute _ _ q127)) :); have q135 := (fun (q133 : Cash.L.D q104 6) =>
                        Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q41) q56 q58 q103 _ _ _ _ (@Cash.L.topD ℝ q5 q41) q61 q97 q133 rfl :); have q136 := (@Cash.L.unpackD ℝ q5 q104 Cash.Proof.Kind.gt
                        (Cash.L.refute _ _ q135) :); have q155 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q136 (Cash.Proof.hmul _ _ _ _ _ q145 q146 q149) q154 :); have q161 := (@Cash.L.weaken ℝ _ q41 1 3 rfl (Cash.L.refute _ _ q106) :);
                        have q162 := (fun (q156 : Cash.L.D q159 3) => Cash.L.orClash _ _ _ _ q160 q161 q156 :); have q163 := (@Cash.L.unpackD ℝ q5 q159 Cash.Proof.Kind.eq (Cash.L.refute _ _ q162) :);
                        have q171 := (Cash.Proof.heqMul _ _ _ q163 (Cash.Proof.mulL _ _ _ _ _ _ q168 q164 q170) :); have q178 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q155 q171 (Cash.Proof.both _ _ _ _ _ _ _ q175 q176 q177) :);
                        have q186 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q132 q178 q185 :); have q315 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q186 q307 q314 :);
                        have q316 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q315 q213 :); (Cash.Proof.hfalse q316 :)
                      exact Classical.byContradiction q317))

def band (u : ℝ) : Band :=
  ⟨k.base.a - k.drift u,k.base.b.b + k.drift u,
    by (set_option backward.isDefEq.respectTransparency false in
        let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
        have q4 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
        have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 1000) q4
        have q6 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre k.base.a 1 Cash.Proof.eps)
        have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) q6 rfl
        have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 k.base.a) q5 q7
        have q9 := Eq.trans (@Cash.Rules.div_rule ℝ q2 k.base.a 1000) q8
        have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (drift k u) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (drift k u)) q10
        have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 999⟩ (Cash.Proof.pre k.base.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (drift k u) 1 Cash.Proof.eps))
        have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q11 q12) (And.right (slow k u))
        have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 k.base.a) q11 (@Cash.Proof.ajs ℝ _ _ _)
        have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (drift k u) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.base.a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
        have q18 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (drift k u) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre k.base.a 1 Cash.Proof.eps)))
        have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q14 q17) q18
        have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 k.base.a) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
          (@Cash.Proof.azr ℝ _ _)) (And.left (span k.base))
        have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999, 0, 999⟩) (⟨999, 0, 999⟩) q6 rfl
        have q23 := Cash.Proof.hmul _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q2 (⟨999, 0, 999⟩) rfl) q22
        have q24 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre k.base.a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨999, 0, 999⟩) (⟨0, 1, 999⟩) rfl
        have q25 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (drift k u) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 999⟩ (Cash.Proof.pre k.base.a 1 Cash.Proof.eps))
        have q28 := fun (q1 : ¬0 < k.base.a - drift k u) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (Cash.Proof.negLT _ _ _ q1) :); have q26 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q23
          (Cash.Proof.left1 _ _ _ _ _ q24 q25) :); have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q26 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q15 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
          (Cash.Proof.hfalse q27 :)
        exact Classical.byContradiction q28), by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := k.base.b
                                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                  let q4 := Cash.Proof.pre q2.a 1 Cash.Proof.eps
                                                  have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2.a) q5
                                                  let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.base.a 1 Cash.Proof.eps)
                                                  let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
                                                  have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 k.base.a) q6 (@Cash.Proof.aj ℝ q3 q7 q8)
                                                  have q10 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.eq _ _ _ q9 (left k)
                                                  have q11 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre k.base.a 1 Cash.Proof.eps)
                                                  have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q11 rfl
                                                  have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                                  have q14 := Cash.Proof.mulL _ _ _ _ _ _ q12 q13 (@Cash.Proof.aj ℝ _ _ _)
                                                  let q15 := Cash.Proof.pre (drift k u) 1 Cash.Proof.eps
                                                  have q16 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (drift k u)) q16
                                                  have q18 := @Cash.Proof.aj ℝ q3 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                                  have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 k.base.a) q17 q18
                                                  have q20 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2.b) (@Cash.Proof.normAtom ℝ q3 (drift k u)) (@Cash.Proof.ajs ℝ _ _ _)
                                                  let q21 := Cash.Proof.pre q2.b 1 Cash.Proof.eps
                                                  have q22 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q23 := Cash.Proof.both _ _ _ _ _ _ _ q16 q22 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                  have q24 := @Cash.Proof.aLeaf ℝ q3 q15 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                  have q25 := @Cash.Proof.aj ℝ q3 q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ q15)
                                                  have q26 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ q15)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                                                  have q27 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q24 q25) q26
                                                  have q28 := Cash.Proof.normSub _ _ _ _ _ q19 (Cash.Proof.normNeg _ _ _ q20 q23) q27
                                                  have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (drift k u)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                    (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (slow k u))
                                                  have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q15) rfl
                                                  have q32 := Cash.Proof.hmul _ _ _ _ _ q30 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q31
                                                  have q33 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q8 _ (@Cash.Proof.normAtom ℝ q3 q2.b) q6 (@Cash.Proof.aj ℝ _ _ q8)) (Band.lt q2)
                                                  have q34 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q8) (Cash.Proof.leaf ⟨2, 0, 0⟩ q15)
                                                  have q35 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q33 q32 q34
                                                  have q38 := fun (q1 : ¬k.base.a - drift k u < q2.b + drift k u) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (Cash.Proof.negLT _ _ _ q1) :);
                                                    have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q35 (@Cash.Proof.both ℝ _ _ _ _ _ q7 q8 _ (@Cash.Proof.left1 ℝ _ q7 _ _ _ q7 (@Cash.Proof.cLeaf ℝ _ q15 _ _ rfl)
                                                    (@Cash.Proof.azr ℝ _ q7)) (@Cash.Proof.right0 ℝ _ _ q8 _ _ q8 (@Cash.Proof.cLeaf ℝ _ q21 _ _ rfl) (@Cash.Proof.azl ℝ _ q8)) (@Cash.Proof.aj ℝ q3 q7 q8)) :);
                                                    have q37 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q10 q14) q36 (@Cash.Proof.both ℝ _ _ _ q7 q8 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q5
                                                    (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q37 :)
                                                  exact Classical.byContradiction q38)⟩

set_option maxHeartbeats 4000000 in
/-- Wings indexed on the spread interval [0,2] (clamped). -/
def wing (u : ℝ) : Wing :=
  { k.base with
    b := k.band u
    fit := by
      constructor <;> dsimp only [band] <;> (first
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := k.base.a
                                                have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                have q5 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                  (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (slow k u))
                                                have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q7 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q6
                                                let q8 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q7 q9
                                                let q11 := Cash.Proof.pre (drift k u) 1 Cash.Proof.eps
                                                have q12 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (drift k u)) q12
                                                have q14 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                                have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q13 q14
                                                have q16 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q17 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q19 := @Cash.Proof.aLeaf ℝ q4 q8 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                have q20 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 1⟩ q8)
                                                have q21 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 q2 2) q10) (Cash.Proof.normNeg _ _ _ q15 q18) (Cash.Proof.right1 _ _ _ _ _ q19 q20)
                                                have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 498⟩) (⟨1, 0, 498⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                                have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 498⟩) (⟨0, 1, 997⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                have q25 := Cash.Proof.mulL _ _ _ _ _ _ q23 q24 (@Cash.Proof.aj ℝ _ _ _)
                                                have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                have q28 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q29 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 1000) q28
                                                have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q29 q30
                                                have q32 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 q2 1000) q31) q13 (@Cash.Proof.ajs ℝ _ _ _)
                                                have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (And.right (slow k u))
                                                have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨500, 0, 498⟩) (⟨0, 500, 498⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                                have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨500, 0, 498⟩) (⟨1, 0, 997⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                have q36 := Cash.Proof.mulL _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj ℝ _ _ _)
                                                have q37 := Cash.Proof.hmul _ _ _ _ _ q33 (@Cash.Proof.hpos ℝ q4 (⟨500, 0, 498⟩) rfl) q36
                                                have q38 := @Cash.Proof.aLeaf ℝ q4 q11 (⟨1, 0, 498⟩) (⟨0, 500, 498⟩) (⟨0, 1, 0⟩) rfl
                                                have q39 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 997⟩) (⟨1, 0, 997⟩) rfl
                                                have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azr ℝ _ _)
                                                have q43 := fun (q1 : ¬q2 / 2 ≤ q2 - drift k u) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Cash.Proof.negLE _ _ _ q1) :); have q26 := (Cash.Proof.hmul _ _ _ _ _ q22
                                                  (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 498⟩) rfl) q25 :); have q41 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q26 q37 q40 :);
                                                  have q42 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q5 q41 q12 :); (Cash.Proof.hfalse q42 :)
                                                exact Classical.byContradiction q43)
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                  (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (slow k u))
                                                have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                have q6 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                have q7 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 1000) q6
                                                let q8 := Cash.Proof.pre k.base.a 1 Cash.Proof.eps
                                                have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q3 q8) rfl
                                                have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 k.base.a) q7 q9
                                                have q11 := Eq.trans (@Cash.Rules.div_rule ℝ q3 k.base.a 1000) q10
                                                let q12 := Cash.Proof.pre (drift k u) 1 Cash.Proof.eps
                                                have q13 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (drift k u)) q13
                                                let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                have q16 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 999⟩ q8) q15
                                                have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q14 q16) (And.right (slow k u))
                                                have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨500, 0, 498⟩) (⟨0, 500, 498⟩) (@Cash.Proof.epsR ℝ q3 q12) rfl
                                                have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨500, 0, 498⟩) (⟨1, 0, 997⟩) (@Cash.Proof.epsR ℝ q3 q8) rfl
                                                have q20 := Cash.Proof.mulL _ _ _ _ _ _ q18 q19 (@Cash.Proof.aj ℝ _ _ _)
                                                have q21 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨500, 0, 498⟩) rfl) q20
                                                have q22 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ q3 k.base.a) (@Cash.Proof.mLeaf ℝ _ _ q8 q8 _ _ _
                                                  (@Cash.Proof.epsL ℝ _ q8) rfl)) q22
                                                have q24 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 k.base.b.b) (@Cash.Proof.normAtom ℝ q3 (drift k u)) (@Cash.Proof.ajs ℝ _ _ _)
                                                let q25 := Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps
                                                have q26 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩ q25)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q8)
                                                have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 498⟩) (⟨0, 2, 498⟩) (@Cash.Proof.epsR ℝ q3 q8) rfl
                                                have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 498⟩) (⟨1, 0, 498⟩) (@Cash.Proof.epsR ℝ q3 q12) rfl
                                                have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 498⟩) (⟨1, 0, 498⟩) (@Cash.Proof.epsR ℝ q3 q25) rfl
                                                have q31 := Cash.Proof.mulL _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj ℝ _ _ _)
                                                let q32 := Cash.Proof.leaf ⟨1, 0, 498⟩ q25
                                                have q33 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 498⟩ q12) q32) (Cash.Proof.leaf ⟨0, 2, 498⟩ q8)
                                                have q35 := @Cash.Proof.aLeaf ℝ q3 q8 (⟨1, 0, 997⟩) (⟨0, 2, 498⟩) (⟨0, 3, 997⟩) rfl
                                                have q36 := @Cash.Proof.aLeaf ℝ q3 q12 (⟨0, 500, 498⟩) (⟨1, 0, 498⟩) (⟨0, 1, 0⟩) rfl
                                                have q37 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 498⟩ q12) q32 (Cash.Proof.leaf ⟨0, 500, 498⟩ q12) q15 (Cash.Proof.node q15 q32) q36 (@Cash.Proof.aj ℝ q3 q15 q32)
                                                have q38 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q15 q32) (Cash.Proof.leaf ⟨0, 3, 997⟩ q8)
                                                have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                have q41 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                have q42 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q41
                                                have q43 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 3) q42 q43
                                                have q45 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 q8) rfl
                                                have q46 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 3 2) q44) (@Cash.Proof.normAtom ℝ q3 k.base.a) q45
                                                have q47 := @Cash.Proof.cLeaf ℝ q3 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 k.base.b.b) q47
                                                have q49 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨3, 0, 1⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
                                                have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q46 q48 q49) (short k)
                                                have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 498⟩) (⟨0, 1, 498⟩) (@Cash.Proof.epsR ℝ q3 q25) rfl
                                                have q52 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨1, 0, 498⟩) (⟨3, 0, 997⟩) (@Cash.Proof.epsR ℝ q3 q8) rfl
                                                have q53 := Cash.Proof.mulL _ _ _ _ _ _ q51 q52 (@Cash.Proof.aj ℝ _ _ _)
                                                have q54 := Cash.Proof.hmul _ _ _ _ _ q50 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 498⟩) rfl) q53
                                                have q57 := fun (q1 : ¬k.base.b.b + drift k u ≤ 2 * k.base.a) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q24 q23 q26)
                                                  (Cash.Proof.negLE _ _ _ q1) :); have q34 := (Cash.Proof.hmul _ _ _ _ _ q27 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 498⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q31 q28 q33) :);
                                                  have q39 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q21 q34 (Cash.Proof.both _ _ _ _ _ _ _ q37 q35 q38) :);
                                                  have q55 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q39 q54 (@Cash.Proof.both ℝ _ _ _ _ _ q15 _ q15 (@Cash.Proof.left1 ℝ _ q15 q32 _ _ q15
                                                  (@Cash.Proof.cLeaf ℝ _ q25 _ _ rfl) (@Cash.Proof.azr ℝ _ q15)) (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azr ℝ _ q15)) :);
                                                  have q56 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q55 q13 :); (Cash.Proof.hfalse q56 :)
                                                exact Classical.byContradiction q57)
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 15)
                                                have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                have q7 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q8 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q7
                                                have q9 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 3) q8 q9
                                                let q11 := Cash.Proof.pre k.base.a 1 Cash.Proof.eps
                                                have q12 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 q11) rfl
                                                have q13 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 3 2) q10) (@Cash.Proof.normAtom ℝ q4 k.base.a) q12
                                                let q14 := Cash.Proof.pre k.base.b.b 1 Cash.Proof.eps
                                                have q15 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 k.base.b.b) q15
                                                have q17 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨3, 0, 1⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                                have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q16 q17) (short k)
                                                have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                  (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (slow k u))
                                                let q20 := Cash.Proof.pre (drift k u) 1 Cash.Proof.eps
                                                have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1973, 0, 9⟩) (⟨1973, 0, 9⟩) (@Cash.Proof.epsR ℝ q4 q20) rfl
                                                have q22 := Cash.Proof.hmul _ _ _ _ _ q19 (@Cash.Proof.hpos ℝ q4 (⟨1973, 0, 9⟩) rfl) q21
                                                have q23 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q24 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 10) q23
                                                have q25 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 0⟩) (⟨1, 0, 9⟩) (⟨17, 0, 9⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 17) q24 q25
                                                have q27 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (drift k u)) q27
                                                have q29 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
                                                have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 k.base.a) q28 q29
                                                have q31 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 17, 9⟩) (@Cash.Proof.epsL ℝ q4 q20) rfl
                                                have q32 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 9⟩) (⟨1, 0, 0⟩) (⟨17, 0, 9⟩) (@Cash.Proof.epsL ℝ q4 q11) rfl
                                                have q33 := Cash.Proof.mulR _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj ℝ _ _ _)
                                                have q34 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 17 10) q26) q30 q33
                                                have q35 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨0, 17, 9⟩) (⟨17, 0, 9⟩) rfl
                                                have q36 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨17, 0, 9⟩) (⟨0, 17, 9⟩) rfl
                                                have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q38 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 k.base.b.b) (@Cash.Proof.normAtom ℝ q4 (drift k u)) (@Cash.Proof.aj ℝ _ _ _)
                                                have q39 := @Cash.Proof.aLeaf ℝ q4 q20 (⟨1, 0, 0⟩) (⟨17, 0, 9⟩) (⟨27, 0, 9⟩) rfl
                                                let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                have q41 := @Cash.Proof.aj ℝ q4 q40 (Cash.Proof.leaf ⟨27, 0, 9⟩ q20)
                                                have q42 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q40 (Cash.Proof.leaf ⟨27, 0, 9⟩ q20)) (Cash.Proof.leaf ⟨0, 17, 9⟩ q11)
                                                have q43 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q39 q41) q42
                                                have q44 := Cash.Proof.normSub _ _ _ _ _ q38 (Cash.Proof.normNeg _ _ _ q34 q37) q43
                                                have q46 := @Cash.Proof.aLeaf ℝ q4 q20 (⟨1973, 0, 9⟩) (⟨27, 0, 9⟩) (⟨200, 0, 0⟩) rfl
                                                have q47 := @Cash.Proof.aj ℝ q4 q40 (Cash.Proof.leaf ⟨200, 0, 0⟩ q20)
                                                have q48 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q40 (Cash.Proof.leaf ⟨200, 0, 0⟩ q20)) (Cash.Proof.leaf ⟨0, 17, 9⟩ q11)
                                                have q49 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q46 q47) q48
                                                have q51 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                have q52 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q53 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 1000) q52
                                                have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                                have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 k.base.a) q53 q54
                                                have q56 := Eq.trans (@Cash.Rules.div_rule ℝ q4 k.base.a 1000) q55
                                                have q57 := Cash.Proof.normSub _ _ _ _ _ q56 q28 (@Cash.Proof.ajs ℝ _ _ _)
                                                have q58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 (And.right (slow k u))
                                                have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) (@Cash.Proof.epsR ℝ q4 q20) rfl
                                                have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨200, 0, 0⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                                have q61 := Cash.Proof.mulL _ _ _ _ _ _ q59 q60 (@Cash.Proof.aj ℝ _ _ _)
                                                have q62 := Cash.Proof.hmul _ _ _ _ _ q58 (@Cash.Proof.hpos ℝ q4 (⟨200, 0, 0⟩) rfl) q61
                                                have q63 := @Cash.Proof.aLeaf ℝ q4 q11 (⟨0, 17, 9⟩) (⟨1, 0, 4⟩) (⟨0, 3, 1⟩) rfl
                                                have q64 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) rfl
                                                have q65 := @Cash.Proof.left1 ℝ _ q40 (Cash.Proof.leaf ⟨200, 0, 0⟩ q20) (Cash.Proof.leaf ⟨0, 200, 0⟩ q20) Cash.Proof.z q40 q64 (@Cash.Proof.azr ℝ q4 q40)
                                                have q66 := @Cash.Proof.aj ℝ q4 q40 (Cash.Proof.leaf ⟨0, 3, 1⟩ q11)
                                                have q69 := fun (q1 : ¬k.base.b.b + drift k u ≤ 17 / 10 * (k.base.a - drift k u)) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                  have q50 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q22 q45 q49 :); have q67 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q50 q62
                                                  (Cash.Proof.both _ _ _ _ _ _ _ q65 q63 q66) :); have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q67 (@Cash.Proof.both ℝ _ _ _ q40 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl)
                                                  (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q68 :)
                                                exact Classical.byContradiction q69)) }

theorem endpoints (u) :
    (k.wing u).b.a = k.base.b.a - k.drift u ∧
    (k.wing u).b.b = k.base.b.b + k.drift u := ⟨by rw [k.left]; rfl,rfl⟩

theorem drift_eq {u} (h : u ∈ Set.Icc (0:ℝ) 2) :
    k.drift u = k.base.a * (k.r * u) := by
  rw [drift,max_eq_left h.1,min_eq_left h.2]

theorem start : k.wing 0 = k.base := by
  have e : k.band 0 = k.base.b := by
    ext <;> simp [band,k.left,drift]
  unfold wing
  apply Wing.mk.injEq .. |>.mpr
  simp [e]

theorem inside (u) : k.base.b ⊆ (k.wing u).b :=
  Band.subset_iff.mpr (by rw [(k.endpoints _).1,(k.endpoints _).2]
                          exact ⟨sub_le_self _ (k.slow u).1,le_add_of_nonneg_right (k.slow u).1⟩)

theorem high (u) : k.base.high ⊆ (k.wing u).high := by
  obtain ⟨l,r⟩ := Band.subset_iff.mp (k.inside u)
  rw [Band.subset_iff,Wing.high_a,Wing.high_b,Wing.high_a,Wing.high_b]
  exact ⟨mul_le_mul_of_nonneg_left l (by positivity),mul_le_mul_of_nonneg_left r (by positivity)⟩

theorem a (u) : (k.wing u).a = k.base.a := rfl
theorem m (u) : (k.wing u).m = k.base.m := rfl
theorem L (u) : (k.wing u).L = k.base.L := rfl

theorem gap {u v} (lo : 0 ≤ u) (mid : u ≤ v) (hi : v ≤ 2) :
    (k.wing v).b.a + (k.r*(v-u)) * k.base.a = (k.wing u).b.a ∧
    (k.wing u).b.b + (k.r*(v-u)) * k.base.a = (k.wing v).b.b := by
  rw [(k.endpoints v).1,(k.endpoints v).2,(k.endpoints u).1,(k.endpoints u).2,
    k.drift_eq ⟨lo.trans mid,hi⟩,k.drift_eq ⟨lo,mid.trans hi⟩]
  constructor <;> ring

set_option maxHeartbeats 4000000 in
private theorem tick {a x y d : ℝ} (p : 0 < a) (h : a/2 ≤ x)
    (e : x + d * a = y) (q : 0 ≤ d) :
    0 ≤ a * (x⁻¹-y⁻¹) ∧ a * (x⁻¹-y⁻¹) ≤ 4*d := by
  have xp : 0 < x := by (set_option backward.isDefEq.respectTransparency false in
                         let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         let qq3 := Cash.Proof.pre x 1 Cash.Proof.eps
                         have qq4 := @Cash.Proof.cLeaf ℝ qq2 qq3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 x) qq4
                         have qq6 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq3)
                         have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq5 qq6
                         have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                         have qq10 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                         have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 a) qq9 qq10
                         have qq12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq11 p
                         have qq13 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre a 1 Cash.Proof.eps)
                         have qq14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq13 rfl
                         have qq15 := Cash.Proof.hmul _ _ _ _ _ qq12 (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 1⟩) rfl) qq14
                         have qq16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have qq17 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps) rfl
                         have qq18 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq2 2) qq17
                         have qq19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 a) qq18 qq14
                         have qq20 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                         have qq21 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq2 a 2) qq19) qq20
                         have qq22 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq3) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                         have qq23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 x) qq21 qq22
                         have qq24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq23 h
                         have qq25 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq3)
                         have qq26 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq15 qq24 (Cash.Proof.right0 _ _ _ _ _ qq20 qq25)
                         have qq27 := @Cash.Proof.cLeaf ℝ qq2 qq3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have qq29 := fun (qq1 : ¬0 < x) => have qq8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq7 (Cash.Proof.negLT _ _ _ qq1) :); have qq28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq8 qq26 qq27 :);
                           (Cash.Proof.hfalse qq28 :)
                         exact Classical.byContradiction qq29)
  have yp : 0 < y := by (set_option backward.isDefEq.respectTransparency false in
                         let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         have qq3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                         have qq4 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
                         have qq5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 d) qq3 qq4
                         have qq6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq5 q
                         have qq7 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                         have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 a) qq3 qq7
                         have qq9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq8 p
                         have qq10 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre a 1 Cash.Proof.eps)
                         have qq11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 qq10) rfl
                         have qq12 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                         have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 x) qq3 qq12
                         have qq14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq13 xp
                         have qq15 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) qq15
                         have qq17 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                         have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq16 qq17
                         have qq20 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 x) (@Cash.Proof.normMul ℝ _ d a _ _ _ (@Cash.Proof.normAtom ℝ qq2 d) (@Cash.Proof.normAtom ℝ qq2 a) qq11) (@Cash.Proof.aj ℝ _ _ _)
                         have qq21 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq22 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre d 1 (Cash.Proof.pre a 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq23 := Cash.Proof.both _ _ _ _ _ _ _ qq21 qq22 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                         have qq24 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre a 1 Cash.Proof.eps)))
                         have qq25 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre a 1 Cash.Proof.eps)))
                           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)))
                         have qq26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) (Cash.Proof.normNeg _ _ _ qq20 qq23) (Cash.Proof.right1 _ _ _ _ _ qq24 qq25)
                         have qq27 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq26 e
                         have qq31 := fun (qq1 : ¬0 < y) => have qq19 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq18 (Cash.Proof.negLT _ _ _ qq1) :); have qq28 := (Cash.Proof.hadd _ _ _ _ _ qq19 qq27 (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                           (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq29 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq14 qq28
                           (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq21 (@Cash.Proof.azl ℝ _ _)) :); have qq30 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq6 qq9 qq11) qq29 qq22 :);
                           (Cash.Proof.hfalse qq30 :)
                         exact Classical.byContradiction qq31)
  rw [inv_sub_inv xp.ne' yp.ne',show y-x=d*a by (set_option backward.isDefEq.respectTransparency false in
                                                 let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                 have qq3 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                 have qq4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 qq3) rfl
                                                 have qq5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 d) (@Cash.Proof.normAtom ℝ qq2 a) qq4
                                                 have qq6 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 x) qq5 (@Cash.Proof.aj ℝ _ _ _)
                                                 let qq7 := Cash.Proof.pre x 1 Cash.Proof.eps
                                                 have qq8 := @Cash.Proof.cLeaf ℝ qq2 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 let qq9 := Cash.Proof.pre d 1 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                 have qq10 := @Cash.Proof.cLeaf ℝ qq2 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have qq11 := Cash.Proof.both _ _ _ _ _ _ _ qq8 qq10 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                 have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) (Cash.Proof.normNeg _ _ _ qq6 qq11) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                   (@Cash.Proof.aj ℝ _ _ _))
                                                 have qq13 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq12 e
                                                 have qq14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq7) rfl
                                                 have qq15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq9) rfl
                                                 have qq16 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre y 1 Cash.Proof.eps)
                                                 have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq16 rfl
                                                 have qq18 := Cash.Proof.mulL _ _ _ _ _ _ qq15 qq17 (@Cash.Proof.aj ℝ _ _ _)
                                                 let qq19 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                                                 have qq20 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7) qq19
                                                 have qq21 := Cash.Proof.heqMul _ _ _ qq13 (Cash.Proof.mulL _ _ _ _ _ _ qq14 qq18 qq20)
                                                 have qq23 := Cash.Proof.normSub _ _ _ _ _ qq5 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normSub ℝ _ y x _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) (@Cash.Proof.normNeg ℝ _ x _ _
                                                   (@Cash.Proof.normAtom ℝ qq2 x) qq8) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq7 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                   (@Cash.Proof.azl ℝ qq2 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ _ _ _ qq19 _ (@Cash.Proof.aj ℝ _ _ _) qq20)
                                                 have qq24 := fun (qq22 : Cash.Proof.cmp Cash.Proof.Kind.gt (y - x) (d * a)) => Cash.Proof.certify _ _ _ _ qq23 qq22
                                                 have qq27 := fun (qq25 : Cash.Proof.cmp Cash.Proof.Kind.gt (d * a) (y - x)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normSub ℝ _ y x _ _ _
                                                   (@Cash.Proof.normAtom ℝ qq2 y) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ qq2 x) qq8) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ qq5 qq10)
                                                   (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) qq25
                                                 have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq7) rfl
                                                 have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq9) rfl
                                                 have qq31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
                                                 have qq32 := Cash.Proof.mulL _ _ _ _ _ _ qq30 qq31 (@Cash.Proof.aj ℝ _ _ _)
                                                 have qq33 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)))
                                                 have qq34 := Cash.Proof.heqMul _ _ _ qq21 (Cash.Proof.mulL _ _ _ _ _ _ qq29 qq32 qq33)
                                                 have qq36 := fun (qq28 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7) qq19)) => have qq35 := (Cash.Proof.hadd _ _ _ _ _ qq28 qq34
                                                   (@Cash.Proof.both ℝ _ _ qq19 _ _ _ _ _ qq8 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z))
                                                   (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) :); (Cash.Proof.hfalse qq35 :)
                                                 have qq39 := fun (qq1 : ¬y - x = d * a) => have qq37 := (Or.resolve_left (Or.imp qq24 qq27 (Cash.Proof.neCases _ _ _ qq1)) qq36 :); have qq38 := (Cash.Proof.hadd _ _ _ _ _ qq21 qq37
                                                   (@Cash.Proof.both ℝ _ _ qq19 _ _ _ _ _ qq8 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z))
                                                   (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) :); (Cash.Proof.hfalse qq38 :)
                                                 exact Classical.byContradiction qq39)]
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let qq2 := x * y
                      let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                      have qq5 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                      have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 a) qq4 qq5
                      have qq7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq6 p
                      let qq9 := Cash.Proof.pre qq2⁻¹ 1 Cash.Proof.eps
                      let qq10 := Cash.Proof.pre d 1 qq9
                      have qq11 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq9)
                      have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 qq11) (@Eq.refl Bool true)
                      have qq14 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre d 1 Cash.Proof.eps)
                      have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR a _ _ _ 1 qq14) rfl
                      have qq16 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
                      have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 d) qq4 qq16
                      have qq18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq17 q
                      have qq20 := fun (qq13 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre d 1 Cash.Proof.eps))) 2) => Cash.L.Product.conflict _ _ _ qq15 5 1 _ (Cash.L.packD _ _ qq18)
                        (Cash.L.packD _ _ qq7) qq13 rfl
                      have qq22 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq3 qq2))
                      have qq28 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre y 1 Cash.Proof.eps)
                      have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 qq28) rfl
                      have qq30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 x) (@Cash.Proof.normAtom ℝ qq3 y) qq29
                      have qq31 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre x 1 (Cash.Proof.pre y 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) (Cash.Proof.normNeg _ _ _ qq30 qq31) (@Cash.Proof.azl ℝ _ _)
                      have qq35 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                      have qq36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 x) qq4 qq35
                      have qq37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq36 xp
                      have qq38 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                      have qq39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 y) qq4 qq38
                      have qq40 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq39 yp
                      have qq42 := fun (qq34 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 (Cash.Proof.pre y 1 Cash.Proof.eps))) 6) => Cash.L.Product.conflict _ _ _ qq29 1 1 _ (Cash.L.packD _ _ qq37)
                        (Cash.L.packD _ _ qq40) qq34 rfl
                      have qq44 := fun (qq27 : qq2 ≤ 0) => have qq33 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq32 qq27 :); have qq43 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq33) (Cash.L.negD _ _ _ qq31
                        (Cash.L.refute _ _ qq42)) :); (Cash.L.botD _ qq43 :)
                      have qq45 := fun (qq21 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9) 6) => have qq26 := (fun (qq23 : 0 < qq2⁻¹) => have qq24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
                        (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq23 :); have qq25 := (Cash.L.intersect _ 1 _
                        (Cash.L.packD _ _ qq24) qq21 :); (Cash.L.botD _ qq25 :) :); (Or.elim (And.left qq22) qq26 qq44 :)
                      have qq47 := fun (qq8 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 qq10)) 2) => Cash.L.Product.conflict _ _ _ qq12 _ _ _ (Cash.L.refute _ _ qq20) (Cash.L.refute _ _ qq45) qq8 rfl
                      have qq48 := Eq.trans (@Cash.Rules.div_rule ℝ qq3 (d * a) qq2) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normMul ℝ _ d a _ _ _ (@Cash.Proof.normAtom ℝ qq3 d) (@Cash.Proof.normAtom ℝ qq3 a) qq15)
                        (@Cash.Proof.normAtom ℝ _ _) qq12)
                      have qq49 := @Cash.Proof.preB ℝ _ a Cash.Proof.eps qq10 qq10 1 1 (@Cash.Proof.epsL ℝ qq3 qq10)
                      have qq50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq49 (@Eq.refl Bool true)
                      have qq51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 a) qq48 qq50
                      let qq52 := Cash.Proof.pre a 2 qq10
                      have qq53 := @Cash.Proof.cLeaf ℝ qq3 qq52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) (Cash.Proof.normNeg _ _ _ qq51 qq53) (@Cash.Proof.azl ℝ _ _)
                      have qq56 := @Cash.Proof.cLeaf ℝ qq3 qq52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq58 := fun (qq1 : ¬0 ≤ a * (d * a / qq2)) => have qq55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq54 (Cash.Proof.negLE _ _ _ qq1) :);
                        (Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ a _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 1 _ 2 (Cash.L.packD _ _ qq7) (Cash.L.refute _ _ qq47) (Cash.L.negD _ _ 1 qq56
                           (Cash.L.packD _ _ qq55)) rfl :)
                      exact Classical.byContradiction qq58)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let qq2 := x * y
                      have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                      let qq5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let qq6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)
                      let qq7 := Cash.Proof.pre a 1 Cash.Proof.eps
                      let qq8 := Cash.Proof.pre d 1 qq7
                      let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                      let qq10 := Cash.Proof.node qq6 qq9
                      let qq11 := Cash.Proof.pre (Cash.L.Lg qq10) 1 Cash.Proof.eps
                      let qq12 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
                      let qq13 := Cash.Proof.pre (Cash.L.Lg qq6) 1 Cash.Proof.eps
                      let qq14 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
                      let qq15 := Cash.Proof.node qq12 qq14
                      have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq5) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 x) qq16 (@Cash.Proof.azr ℝ qq5 qq6)
                      have qq18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq17 xp
                      let qq20 := Cash.Proof.pre qq2⁻¹ 1 Cash.Proof.eps
                      have qq21 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq20)
                      have qq22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 qq21) (@Eq.refl Bool true)
                      have qq24 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq5 qq2))
                      let qq30 := Cash.Proof.pre y 1 Cash.Proof.eps
                      have qq31 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq30)
                      have qq32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq31 rfl
                      have qq33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 x) (@Cash.Proof.normAtom ℝ qq5 y) qq32
                      have qq34 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre x 1 qq30) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq5) (Cash.Proof.normNeg _ _ _ qq33 qq34) (@Cash.Proof.azl ℝ _ _)
                      let qq38 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq30
                      have qq39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 y) qq16 (@Cash.Proof.azr ℝ qq5 qq38)
                      have qq40 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq39 yp
                      have qq42 := fun (qq37 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 qq30)) 6) => Cash.L.Product.conflict _ _ _ qq32 1 1 _ (Cash.L.packD _ _ qq18) (Cash.L.packD _ _ qq40) qq37 rfl
                      have qq44 := fun (qq29 : qq2 ≤ 0) => have qq36 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq35 qq29 :); have qq43 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq36) (Cash.L.negD _ _ _ qq34
                        (Cash.L.refute _ _ qq42)) :); (Cash.L.botD _ qq43 :)
                      have qq45 := fun (qq23 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq20) 6) => have qq28 := (fun (qq25 : 0 < qq2⁻¹) => have qq26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
                        (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq5) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq25 :); have qq27 := (Cash.L.intersect _ 1 _
                        (Cash.L.packD _ _ qq26) qq23 :); (Cash.L.botD _ qq27 :) :); (Or.elim (And.left qq24) qq28 qq44 :)
                      let qq47 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre a 1 qq20))
                      let qq48 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
                      have qq49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 a) qq16 (@Cash.Proof.azr ℝ qq5 qq48)
                      have qq50 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq49 p
                      let qq52 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre a 2 qq20))
                      let qq53 := Cash.Proof.pre d 1 Cash.Proof.eps
                      have qq54 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ qq53)
                      have qq55 := @Cash.Proof.cLeaf ℝ qq5 qq53 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                      have qq56 := Cash.Proof.left1 _ _ _ _ _ qq55 (@Cash.Proof.azr ℝ qq5 qq52)
                      have qq57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq53) rfl
                      let qq58 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq53
                      have qq59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 d) qq16 (@Cash.Proof.azr ℝ qq5 qq58)
                      have qq60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq59 q
                      have qq61 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq5 (⟨4, 0, 0⟩) rfl) qq57 (Cash.L.packD _ _ qq60)
                      have qq62 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq7)
                      have qq63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq62 rfl
                      have qq64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 d) (@Cash.Proof.normAtom ℝ qq5 a) qq63
                      have qq65 := Cash.Proof.normMul _ _ _ _ _ qq64 (@Cash.Proof.normAtom ℝ qq5 (qq2⁻¹)) qq22
                      have qq66 := Eq.trans (@Cash.Rules.div_rule ℝ qq5 (d * a) qq2) qq65
                      have qq67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ d qq7 _ _ 1 (@Cash.Proof.preB ℝ _ a _ qq20 qq20 1 1 (@Cash.Proof.epsL ℝ qq5 qq20))) rfl
                      have qq68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 a) qq66 qq67
                      have qq69 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq53) rfl
                      have qq70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 4) (@Cash.Proof.normAtom ℝ qq5 d) qq69
                      have qq71 := @Cash.Proof.cLeaf ℝ qq5 qq53 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                      have qq72 := @Cash.Proof.aj ℝ qq5 qq52 (Cash.Proof.leaf ⟨0, 4, 0⟩ qq53)
                      have qq73 := Cash.Proof.normSub _ _ _ _ _ qq68 (Cash.Proof.normNeg _ _ _ qq70 qq71) qq72
                      let qq75 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ qq53)) 1 Cash.Proof.eps
                      have qq76 := @Cash.Proof.cLeaf ℝ qq5 qq75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let qq77 := Cash.Proof.pre (Cash.L.Lg qq52) 1 Cash.Proof.eps
                      let qq78 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq77
                      have qq79 := Cash.Proof.left0 _ _ _ _ _ qq76 (@Cash.Proof.azl ℝ qq5 qq78)
                      have qq80 := @Cash.Proof.cLeaf ℝ qq5 qq75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq81 := @Cash.Proof.cLeaf ℝ qq5 qq77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq82 := Cash.Proof.both _ _ _ _ _ _ _ qq80 qq81 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      let qq83 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq75
                      let qq84 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq77
                      let qq85 := Cash.Proof.node qq83 qq84
                      let qq96 := Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps
                      let qq97 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq96
                      let qq98 := Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps
                      let qq99 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq98
                      let qq100 := Cash.Proof.pre (Cash.L.Lg qq9) 1 Cash.Proof.eps
                      let qq101 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq100
                      let qq102 := Cash.Proof.node qq99 qq101
                      let qq103 := Cash.Proof.node qq97 qq102
                      have qq104 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ qq2 qq2 _ _ qq33 qq33 (@Cash.Proof.normAtom ℝ qq5 (qq2⁻¹))) (@Cash.Proof.normAtom ℝ qq5 (log qq2⁻¹))
                      let qq105 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq100
                      let qq106 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq98
                      have qq107 := @Cash.Proof.cLeaf ℝ qq5 qq98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq108 := @Cash.Proof.cLeaf ℝ qq5 qq100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq109 := Cash.Proof.both _ _ _ _ _ _ _ qq107 qq108 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      let qq110 := Cash.Proof.node qq106 qq105
                      have qq111 := @Cash.Proof.left1 ℝ _ qq97 qq102 qq110 Cash.Proof.z qq97 qq109 (@Cash.Proof.azr ℝ qq5 qq97)
                      have qq112 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq9) qq104 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq47) qq22 (@Cash.Proof.ajs ℝ qq5 qq105 qq106) qq111
                      have qq116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq96) (@Eq.refl Bool true)
                      have qq117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq98) rfl
                      have qq118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq100) rfl
                      have qq119 := Cash.Proof.mulL _ _ _ _ _ _ qq117 qq118 (@Cash.Proof.aj ℝ qq5 qq106 qq105)
                      let qq120 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq96
                      have qq121 := Cash.Proof.mulL _ _ _ _ _ _ qq116 qq119 (@Cash.Proof.aj ℝ qq5 qq120 qq110)
                      let qq123 := Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps
                      let qq124 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq123
                      let qq125 := Cash.Proof.node qq83 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq124)
                      have qq126 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                      have qq127 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                      have qq128 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have qq129 := Cash.L.assemble _ _ _ _ _ _ qq126 qq126 (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq127 qq128
                      let qq130 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq123
                      have qq131 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq130
                      have qq132 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have qq133 := @Cash.Proof.cLeaf ℝ qq5 qq123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq134 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq124 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                        (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq130 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq132 qq133 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq135 := Cash.Proof.left1 _ _ _ _ _ qq134 (@Cash.Proof.azr ℝ qq5 qq83)
                      have qq136 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq129 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq58) qq54 qq69 qq131 qq135
                      let qq151 := Cash.Proof.pre (Cash.L.Lg qq48) 1 Cash.Proof.eps
                      let qq152 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq151
                      let qq153 := Cash.Proof.node (Cash.Proof.node qq97 qq84) qq152
                      have qq154 := @Cash.Proof.cLeaf ℝ qq5 qq96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq155 := @Cash.Proof.left0 ℝ _ qq120 qq78 qq97 Cash.Proof.z qq78 qq154 (@Cash.Proof.azl ℝ qq5 qq78)
                      have qq156 := @Cash.Proof.cLeaf ℝ qq5 qq151 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let qq157 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq151
                      have qq158 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq120 qq78) qq157 qq97 qq152 qq78 Cash.Proof.z qq78 qq155 qq156 (@Cash.Proof.azr ℝ qq5 qq78)
                      have qq159 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq48) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq47) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq52) qq67
                        (@Cash.Proof.ajs ℝ qq5 qq152 qq97) qq158
                      have qq161 := @Cash.Proof.cLeaf ℝ qq5 qq96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq162 := @Cash.Proof.both ℝ _ qq97 qq84 qq120 qq78 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq161 qq81 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq163 := @Cash.Proof.cLeaf ℝ qq5 qq151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq164 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq97 qq84) qq152 (Cash.Proof.node qq120 qq78) qq157 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq162 qq163 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      let qq169 := Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps
                      let qq170 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq169
                      let qq171 := Cash.Proof.pre (log qq2) 1 Cash.Proof.eps
                      let qq172 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq171
                      let qq173 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
                      let qq174 := Cash.Proof.node qq172 qq173
                      let qq175 := Cash.Proof.node qq170 qq174
                      have qq176 := Cash.L.linkGiven _ _ _ qq33 (@Cash.Proof.normAtom ℝ qq5 (log qq2))
                      have qq177 := @Cash.Proof.cLeaf ℝ qq5 qq169 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq178 := @Cash.Proof.cLeaf ℝ qq5 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let qq179 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq171
                      have qq180 := Cash.Proof.left1 _ _ _ _ _ qq178 (@Cash.Proof.azr ℝ qq5 qq179)
                      have qq181 := Cash.Proof.both _ _ _ _ _ _ _ qq177 qq180 (@Cash.Proof.azl ℝ qq5 qq179)
                      have qq182 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq6) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq38) qq176 qq32 (@Cash.Proof.ajs ℝ qq5 qq173 qq170) qq181
                      have qq183 := @Cash.Proof.cLeaf ℝ qq5 qq169 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq184 := @Cash.Proof.cLeaf ℝ qq5 qq171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq185 := @Cash.Proof.cLeaf ℝ qq5 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq186 := Cash.Proof.both _ _ _ _ _ _ _ qq184 qq185 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      let qq187 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq169
                      let qq188 := Cash.Proof.node qq179 qq14
                      have qq189 := @Cash.Proof.both ℝ _ qq170 qq174 qq187 qq188 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq183 qq186 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq191 := fun (qq168 : Cash.L.D qq175 3) => Cash.L.orClash _ _ _ _ qq182 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ qq42)) (Cash.L.negD _ _ _ qq189 qq168)
                      have qq192 := @Cash.L.unpackD ℝ qq5 qq175 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq191)
                      have qq193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq169) (@Eq.refl Bool true)
                      have qq194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq171) rfl
                      have qq195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq13) rfl
                      have qq196 := Cash.Proof.mulL _ _ _ _ _ _ qq194 qq195 (@Cash.Proof.aj ℝ qq5 qq179 qq14)
                      have qq197 := @Cash.Proof.mulL ℝ _ qq170 qq174 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq187 qq188 (Cash.Proof.node qq187 qq188) qq193 qq196 (@Cash.Proof.aj ℝ qq5 qq187 qq188)
                      let qq199 := Cash.Proof.node qq105 (Cash.Proof.node qq157 qq124)
                      have qq204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq100) rfl
                      have qq205 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq151) rfl
                      have qq206 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq123) (@Eq.refl Bool true)
                      let qq207 := Cash.Proof.node qq152 qq130
                      have qq208 := @Cash.Proof.mulL ℝ _ qq157 qq124 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq152 qq130 qq207 qq205 qq206 (@Cash.Proof.aj ℝ qq5 qq152 qq130)
                      have qq209 := Cash.Proof.mulL _ _ _ _ _ _ qq204 qq208 (@Cash.Proof.aj ℝ qq5 qq101 qq207)
                      let qq211 := Cash.Proof.node qq187 qq101
                      let qq212 := Cash.Proof.node qq84 qq211
                      have qq213 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq84 qq211) (@Cash.Proof.aj ℝ qq5 qq97 qq212)
                      have qq214 := @Cash.Proof.aLeaf ℝ qq5 qq151 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      let qq215 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq151
                      have qq216 := Cash.Proof.right0 _ _ _ _ _ qq214 (@Cash.Proof.aj ℝ qq5 qq215 qq130)
                      let qq217 := Cash.Proof.node qq215 qq130
                      have qq218 := Cash.Proof.right0 _ _ _ _ _ qq216 (@Cash.Proof.aj ℝ qq5 qq217 qq188)
                      have qq219 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq97 qq212) (Cash.Proof.node qq217 qq188)
                      have qq221 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have qq222 := @Cash.Proof.aj ℝ qq5 qq215 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have qq223 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq133 qq221) qq222
                      let qq224 := Cash.Proof.node qq215 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have qq225 := Cash.Proof.right0 _ _ _ _ _ qq223 (@Cash.Proof.aj ℝ qq5 qq224 qq188)
                      have qq226 := @Cash.Proof.cLeaf ℝ qq5 qq77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq227 := @Cash.Proof.right0 ℝ _ qq84 qq211 qq78 Cash.Proof.z qq211 qq226 (@Cash.Proof.azl ℝ qq5 qq211)
                      let qq228 := Cash.Proof.node qq97 qq211
                      have qq229 := @Cash.Proof.right1 ℝ _ qq97 qq212 qq78 qq211 qq228 qq227 (@Cash.Proof.aj ℝ qq5 qq97 qq211)
                      let qq230 := Cash.Proof.node qq224 qq188
                      have qq231 := Cash.Proof.both _ _ _ _ _ _ _ qq229 qq225 (@Cash.Proof.aj ℝ qq5 qq228 qq230)
                      have qq233 := @Cash.Proof.cLeaf ℝ qq5 qq100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq234 := @Cash.Proof.right1 ℝ _ qq187 qq101 qq105 Cash.Proof.z qq187 qq233 (@Cash.Proof.azr ℝ qq5 qq187)
                      let qq235 := Cash.Proof.node qq106 qq187
                      have qq236 := @Cash.Proof.left1 ℝ _ qq106 qq105 qq211 qq187 qq235 qq234 (@Cash.Proof.aj ℝ qq5 qq106 qq187)
                      have qq237 := Cash.Proof.both _ _ _ _ _ _ _ qq154 qq236 (@Cash.Proof.azl ℝ qq5 qq235)
                      have qq238 := @Cash.Proof.right0 ℝ _ qq228 qq230 (Cash.Proof.node qq120 qq110) qq235 (Cash.Proof.node qq235 qq230) qq237 (@Cash.Proof.aj ℝ qq5 qq235 qq230)
                      let qq241 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq7
                      let qq242 := Cash.Proof.pre (Cash.L.Lg qq241) 1 Cash.Proof.eps
                      let qq243 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq242
                      let qq244 := Cash.Proof.node (Cash.Proof.node qq152 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq243
                      have qq245 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq241
                      have qq246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq7) rfl
                      have qq247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                      have qq248 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq249 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ qq5 Cash.L.Rules.realLaw) qq126 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq247 qq248
                      have qq250 := @Cash.Proof.aj ℝ qq5 qq152 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have qq251 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq252 := Cash.Proof.both _ _ _ _ _ _ _ qq156 qq251 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      let qq253 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq242
                      have qq254 := Cash.Proof.left0 _ _ _ _ _ qq252 (@Cash.Proof.azl ℝ qq5 qq253)
                      have qq255 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq48) qq249 qq245 qq246 qq250 qq254
                      have qq256 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq246 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ qq50))
                      have qq258 := fun (qq240 : Cash.L.D qq244 3) => Cash.L.orClash _ _ _ _ qq255 qq256 (@Cash.L.negD ℝ _ qq244 _ 3 (@Cash.Proof.both ℝ _ _ qq243 _ qq253 _ _ _ (@Cash.Proof.both ℝ _ qq152 _ qq157 _ _ _ _ qq163 qq248
                        (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ qq242 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) qq240)
                      have qq259 := @Cash.L.unpackD ℝ qq5 qq244 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq258)
                      have qq260 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq242) rfl
                      have qq261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq151) rfl
                      have qq262 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have qq263 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) qq262 rfl
                      have qq264 := Cash.Proof.mulL _ _ _ _ _ _ qq261 qq263 (@Cash.Proof.aj ℝ _ _ _)
                      have qq265 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ qq151) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                        (Cash.Proof.leaf ⟨2, 0, 0⟩ qq242)
                      have qq266 := Cash.Proof.heqMul _ _ _ qq259 (Cash.Proof.mulL _ _ _ _ _ _ qq264 qq260 qq265)
                      have qq267 := @Cash.Proof.cLeaf ℝ qq5 qq242 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq268 := Cash.Proof.both _ _ _ _ _ _ _ qq267 qq178 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      let qq270 := Cash.Proof.node qq253 qq14
                      have qq271 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq272 := Cash.Proof.left0 _ _ _ _ _ qq271 (@Cash.Proof.azl ℝ qq5 qq241)
                      have qq273 := Cash.Proof.left1 _ _ _ _ _ qq178 (@Cash.Proof.azr ℝ qq5 qq253)
                      have qq274 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq246 (Cash.L.packD _ _ qq50)
                      have qq275 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq276 := @Cash.Proof.cLeaf ℝ qq5 qq7 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have qq277 := Cash.Proof.both _ _ _ _ _ _ _ qq275 qq276 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq278 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have qq279 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                      have qq280 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq5 2) qq279
                      have qq281 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 a) qq280 qq246
                      have qq282 := @Cash.Proof.cLeaf ℝ qq5 qq7 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have qq283 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq5 a 2) qq281) qq282
                      have qq284 := @Cash.Proof.aj ℝ qq5 qq6 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq7)
                      have qq285 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 x) qq283 qq284
                      have qq286 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq285 h
                      have qq288 := fun (qq269 : Cash.L.D qq270 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq245 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq6) qq272 qq273 _ _ 6 _ qq274 (@Cash.L.topD ℝ qq5 qq6) (Cash.L.negD _ _ 5 qq277
                        (Cash.L.packD _ _ qq286)) qq269 rfl
                      let qq289 := Cash.Proof.node qq243 qq173
                      have qq290 := @Cash.L.negD ℝ _ qq270 qq289 6 qq268 (Cash.L.refute _ _ qq288)
                      have qq291 := @Cash.L.unpackD ℝ qq5 qq289 Cash.Proof.Kind.ge qq290
                      have qq292 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq242) rfl
                      have qq293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq13) rfl
                      have qq294 := Cash.Proof.mulL _ _ _ _ _ _ qq292 qq293 (@Cash.Proof.aj ℝ _ _ _)
                      have qq295 := Cash.Proof.hmul _ _ _ _ _ qq291 (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq294
                      have qq296 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq266 qq295 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq242 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
                        (@Cash.Proof.aj ℝ _ _ _))
                      have qq297 := Cash.Proof.both _ _ _ _ _ _ _ qq107 qq184 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq298 := @Cash.Proof.cLeaf ℝ qq5 qq171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq299 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (log qq2)) qq298
                      have qq300 := @Cash.Proof.cLeaf ℝ qq5 qq98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq301 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (log qq2⁻¹)) qq300
                      have qq302 := @Cash.Proof.normSub ℝ _ (-log qq2) (log qq2⁻¹) qq172 qq99 (Cash.Proof.node qq99 qq172) qq299 qq301 (@Cash.Proof.ajs ℝ qq5 qq172 qq99)
                      have qq303 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq302 (And.right (And.right (Cash.L.Rules.inv qq2)))
                      have qq304 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq106 qq179) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq297 (Cash.L.packD _ _ qq303))
                      have qq305 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq98) rfl
                      have qq306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq171) rfl
                      have qq307 := Cash.Proof.mulL _ _ _ _ _ _ qq305 qq306 (@Cash.Proof.aj ℝ qq5 qq99 qq172)
                      let qq309 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq11
                      let qq310 := Cash.Proof.node qq170 qq309
                      have qq311 := @Cash.Proof.left0 ℝ _ qq187 qq12 qq170 Cash.Proof.z qq12 qq177 (@Cash.Proof.azl ℝ qq5 qq12)
                      have qq312 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 x) qq64 (@Cash.Proof.aj ℝ qq5 qq6 qq9)
                      have qq313 := @Cash.Proof.cLeaf ℝ qq5 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq314 := Cash.Proof.both _ _ _ _ _ _ _ qq275 qq313 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq315 := @Cash.Proof.ajs ℝ qq5 qq38 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8)
                      have qq316 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8) qq38)
                      have qq317 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 y) (Cash.Proof.normNeg _ _ _ qq312 qq314) (Cash.Proof.right1 _ _ _ _ _ qq315 qq316)
                      have qq318 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq317 e
                      have qq319 := @Cash.Proof.cLeaf ℝ qq5 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq320 := @Cash.Proof.cLeaf ℝ qq5 qq30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq321 := Cash.Proof.both _ _ _ _ _ _ _ qq319 qq320 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq322 := Cash.Proof.both _ _ _ _ _ _ _ qq271 qq321 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq323 := @Cash.Proof.cLeaf ℝ qq5 qq30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq324 := Cash.Proof.left1 _ _ _ _ _ qq323 (@Cash.Proof.azr ℝ qq5 qq9)
                      have qq325 := Cash.Proof.left1 _ _ _ _ _ qq324 (@Cash.Proof.aj ℝ qq5 qq6 qq9)
                      have qq326 := @Cash.Proof.cLeaf ℝ qq5 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq327 := Cash.Proof.both _ _ _ _ _ _ _ qq183 qq326 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq330 := fun (qq308 : Cash.L.D qq310 3) => have qq328 := (@Cash.L.negD ℝ _ qq310 (Cash.Proof.node qq187 qq12) 3 qq327 qq308 :);
                        (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq10) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq38) qq325 qq311 _ _ 4 3 (@Cash.L.topD ℝ qq5 qq10) (@Cash.L.topD ℝ qq5 qq38)
                           (Cash.L.negD _ _ 4 qq322 (Cash.L.packD _ _ qq318)) qq328 (@Eq.refl Bool true) :)
                      have qq331 := @Cash.L.unpackD ℝ qq5 qq310 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq330)
                      have qq332 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq304 qq307) qq331 (@Cash.Proof.both ℝ _ qq99 qq172 qq170 qq309 _ _ _ (@Cash.Proof.aj ℝ _ qq99 qq170) (@Cash.Proof.ajs ℝ _ qq172 qq309)
                        (@Cash.Proof.aj ℝ _ _ _))
                      have qq333 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq296 qq332 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                        (@Cash.Proof.aj ℝ _ _ _))
                      have qq334 := Cash.Proof.both _ _ _ _ _ _ _ qq300 qq177 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq335 := @Cash.Proof.cLeaf ℝ qq5 qq151 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have qq336 := Cash.Proof.both _ _ _ _ _ _ _ qq335 qq132 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq337 := @Cash.Proof.right1 ℝ _ qq309 qq172 qq179 Cash.Proof.z qq309 qq298 (@Cash.Proof.azr ℝ qq5 qq309)
                      have qq338 := @Cash.Proof.aLeaf ℝ qq5 qq13 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                      let qq339 := Cash.Proof.node qq309 qq173
                      have qq340 := @Cash.Proof.both ℝ _ qq179 qq14 (Cash.Proof.node qq309 qq172) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq13) qq309 qq173 qq339 qq337 qq338 (@Cash.Proof.aj ℝ qq5 qq309 qq173)
                      have qq341 := Cash.Proof.both _ _ _ _ _ _ _ qq336 qq340 (@Cash.Proof.azl ℝ qq5 qq339)
                      have qq342 := Cash.Proof.both _ _ _ _ _ _ _ qq334 qq341 (@Cash.Proof.azl ℝ qq5 qq339)
                      have qq344 := @Cash.Proof.cLeaf ℝ qq5 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq345 := Cash.Proof.both _ _ _ _ _ _ _ qq344 qq178 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                      have qq347 := fun (qq1 : ¬a * (d * a / qq2) ≤ 4 * d) => have qq74 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq73 (Cash.Proof.negLE _ _ _ qq1) :); have qq87 := (fun (qq51 : Cash.L.D qq52 6) =>
                        Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq52) qq54 qq56 qq79 _ _ 1 7 qq51 qq61 (Cash.L.packD _ _ qq74) (Cash.L.negD _ _ _ qq82 (@Cash.L.topD ℝ qq5 qq85))
                        (@Eq.refl Bool true) :); have qq89 := (fun (qq46 : Cash.L.D qq47 6) => Cash.L.Product.conflict _ _ _ qq67 1 _ _ (Cash.L.packD _ _ qq50) qq46 (Cash.L.refute _ _ qq87) (@Eq.refl Bool true) :); have qq91 := (fun
                        (qq19 : Cash.L.D qq9 6) => Cash.L.Product.conflict _ _ _ qq22 _ _ _ qq19 (Cash.L.refute _ _ qq45) (Cash.L.refute _ _ qq89) rfl :); have qq93 := (fun (qq4 : Cash.L.D qq15 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                        (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq10) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq6) (@Cash.Proof.ajs ℝ qq5 qq9 qq6) (@Cash.Proof.left1 ℝ _ qq12 qq14 _ _ qq12 (@Cash.Proof.cLeaf ℝ _ qq13 _ _ rfl)
                        (@Cash.Proof.azr ℝ _ qq12)) _ 1 _ _ (@Cash.L.topD ℝ qq5 qq10) (Cash.L.packD _ _ qq18) (Cash.L.refute _ _ qq91) qq4 rfl :); have qq94 := (@Cash.L.unpackD ℝ qq5 qq15 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq93) :);
                        have qq113 := (@Cash.L.weaken ℝ _ qq47 1 3 rfl (Cash.L.refute _ _ qq89) :); have qq114 := (fun (qq95 : Cash.L.D qq103 3) => Cash.L.orClash _ _ _ _ qq112 qq113 qq95 :);
                        have qq115 := (@Cash.L.unpackD ℝ qq5 qq103 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq114) :); have qq139 := (fun (qq137 : Cash.L.D qq58 6) => Cash.L.Product.conflict _ _ _ qq63 _ 1 _ qq137 (Cash.L.packD _ _ qq50)
                        (Cash.L.refute _ _ qq91) rfl :); have qq140 := (@Cash.L.weaken ℝ _ qq58 1 3 rfl (Cash.L.refute _ _ qq139) :); have qq141 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨4, 0, 0⟩) rfl) qq57 qq140 :);
                        have qq142 := (fun (qq122 : Cash.L.D qq125 3) => Cash.L.orClash _ _ _ _ qq136 qq141 qq122 :); have qq143 := (@Cash.L.unpackD ℝ qq5 qq125 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq142) :);
                        have qq145 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨4, 0, 0⟩) rfl) qq57 (Cash.L.refute _ _ qq139) :); have qq147 := (fun (qq144 : Cash.L.D qq85 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                        (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq52) qq54 qq56 qq79 _ _ 1 6 (@Cash.L.topD ℝ qq5 qq52) qq145 (Cash.L.packD _ _ qq74) (@Cash.L.negD ℝ _ qq85 _ 5 qq82 qq144) rfl :); have qq148 := (@Cash.L.unpackD ℝ qq5
                        (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq75) qq78) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq82 (Cash.L.refute _ _ qq147)) :); have qq149 := (Cash.Proof.hadd _ _ _ _ _ qq143 qq148
                        (@Cash.Proof.left0 ℝ _ qq83 _ _ qq78 _ (@Cash.Proof.right0 ℝ _ _ qq78 qq83 _ qq78 qq80 (@Cash.Proof.azl ℝ qq5 qq78)) (@Cash.Proof.aj ℝ _ qq78 _)) :); have qq160 := (@Cash.L.weaken ℝ _ qq52 1 3 rfl
                        (Cash.L.refute _ _ qq87) :); have qq166 := (fun (qq150 : Cash.L.D qq153 3) => Cash.L.orClash _ _ _ _ qq159 qq160 (Cash.L.negD _ _ _ qq164 qq150) :); have qq167 := (@Cash.L.unpackD ℝ qq5 qq153 Cash.Proof.Kind.eq
                        (Cash.L.refute _ _ qq166) :); have qq200 := (@Cash.L.weaken ℝ _ qq9 1 3 rfl (Cash.L.refute _ _ qq91) :); have qq202 := (fun (qq198 : Cash.L.D qq199 3) => Cash.L.orClash _ _ _ _
                        (@Cash.L.prodLinked ℝ _ _ qq58 qq48 qq9 qq130 qq152 qq105 _ qq199 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq58) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq48)
                        (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq9) qq63 (@Cash.Proof.ajs ℝ _ qq130 qq152) (@Cash.Proof.left1 ℝ _ qq105 _ _ _ qq105 (@Cash.Proof.both ℝ _ qq157 qq124 qq152 qq130 _ _ _ qq156 qq133
                        (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ qq105))) qq200 qq198 :); have qq203 := (@Cash.L.unpackD ℝ qq5 qq199 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq202) :); have qq210 := (Cash.Proof.hadd _ _ _ _ _
                        (Cash.Proof.heqMul _ _ _ qq192 qq197) (Cash.Proof.heqMul _ _ _ qq203 qq209) (@Cash.Proof.both ℝ _ qq187 qq188 qq101 qq207 _ _ _ (@Cash.Proof.aj ℝ _ qq187 qq101) (@Cash.Proof.ajs ℝ _ qq188 qq207)
                        (@Cash.Proof.aj ℝ _ _ _)) :); have qq220 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq167 qq210 (Cash.Proof.both _ _ _ _ _ _ _ qq213 qq218 qq219) :);
                        have qq232 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq149 qq220 qq231 :); have qq239 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ qq115 qq121) qq232 qq238 :);
                        have qq343 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq239 qq333 qq342 :); have qq346 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq94 qq343 qq345 :); (Cash.Proof.hfalse qq346 :)
                      exact Classical.byContradiction qq347))

set_option maxHeartbeats 4000000 in
theorem increase {u v} (lo : 0 ≤ u) (mid : u ≤ v) (hi : v ≤ 2) :
    0 ≤ (k.wing v).p - (k.wing u).p ∧
    (k.wing v).p - (k.wing u).p ≤ 8*k.r*(v-u) := by
  rw [Wing.p,Wing.p,k.a,k.a,Band.mu,Band.mu]
  obtain ⟨i,j⟩ := k.gap lo mid hi
  have p := k.base.scale.freq
  have q : 0 ≤ k.r * (v-u) := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                  have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.r 1 Cash.Proof.eps))
                                  have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 k.r) q3 q4
                                  have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (And.left (spread k))
                                  have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 u) q7
                                  have q9 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
                                  have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 v) q8 q9
                                  have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 mid
                                  have q12 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre u 1 Cash.Proof.eps)
                                  have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL k.r _ _ _ 1 q12) rfl
                                  have q14 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre v 1 Cash.Proof.eps)
                                  have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.r _ _ _ 1 q14) rfl
                                  have q16 := Cash.Proof.mulR _ _ _ _ _ _ q13 q15 (@Cash.Proof.ajs ℝ _ _ _)
                                  have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 k.r) q10 q16
                                  have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.r 1 (Cash.Proof.pre v 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre k.r 1 (Cash.Proof.pre u 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                  have q21 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre k.r 1 (Cash.Proof.pre v 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.r 1
                                    (Cash.Proof.pre u 1 Cash.Proof.eps))))
                                  have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q17 q20) q21
                                  have q25 := fun (q1 : ¬0 ≤ k.r * (v - u)) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (Cash.Proof.negLE _ _ _ q1) :); have q24 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                                    (Cash.Proof.hmul _ _ _ _ _ q6 q11 q16) q23 q20 :); (Cash.Proof.hfalse q24 :)
                                  exact Classical.byContradiction q25)
  have l := tick p (k.wing v).fit.lower i q
  have r := tick p ((k.wing u).fit.lower.trans (k.wing u).b.lt.le) j q
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let qq2 := k.base.a
                      let qq3 := (wing k v).b.a⁻¹
                      let qq4 := (wing k v).b.b⁻¹
                      let qq5 := (wing k u).b.a⁻¹
                      let qq6 := (wing k u).b.b⁻¹
                      let qq7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let qq8 := Cash.Proof.pre qq3 1 Cash.Proof.eps
                      have qq9 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq8)
                      have qq10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq9 (@Eq.refl Bool true)
                      let qq11 := Cash.Proof.pre qq5 1 Cash.Proof.eps
                      have qq12 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq11)
                      have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq12 (@Eq.refl Bool true)
                      let qq14 := Cash.Proof.pre qq2 1 qq8
                      let qq15 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq14
                      let qq16 := Cash.Proof.pre qq2 1 qq11
                      let qq17 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq16
                      have qq18 := Cash.Proof.mulR _ _ _ _ _ _ qq10 qq13 (@Cash.Proof.ajs ℝ qq7 qq15 qq17)
                      have qq19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) (@Cash.Proof.normSub ℝ _ qq3 qq5 _ _ _ (@Cash.Proof.normAtom ℝ _ qq3) (@Cash.Proof.normNeg ℝ _ qq5 _ _ (@Cash.Proof.normAtom ℝ _ qq5)
                        (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) qq18
                      have qq20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq7) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                      have qq21 := Cash.Proof.normSub _ _ _ _ _ qq19 qq20 (@Cash.Proof.azr ℝ _ _)
                      have qq22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq21 (And.left l)
                      let qq23 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                      have qq24 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq23)
                      have qq25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq24 (@Eq.refl Bool true)
                      let qq26 := Cash.Proof.pre qq2 1 qq23
                      let qq27 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq26
                      have qq28 := Cash.Proof.mulR _ _ _ _ _ _ qq10 qq25 (@Cash.Proof.ajs ℝ qq7 qq15 qq27)
                      have qq29 := @Cash.Proof.cLeaf ℝ qq7 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let qq30 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq23
                      have qq31 := @Cash.Proof.normNeg ℝ _ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq23) qq30 (@Cash.Proof.normAtom ℝ qq7 qq4) qq29
                      have qq32 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq8) qq30
                      have qq33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq3) qq31 qq32
                      have qq34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq33 qq28
                      have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq12 rfl
                      let qq36 := Cash.Proof.pre qq6 1 Cash.Proof.eps
                      have qq37 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq36)
                      have qq38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq37 (@Eq.refl Bool true)
                      let qq39 := Cash.Proof.pre qq2 1 qq36
                      let qq40 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq39
                      let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq16
                      have qq42 := Cash.Proof.mulR _ _ _ _ _ _ qq38 qq35 (@Cash.Proof.aj ℝ qq7 qq40 qq41)
                      have qq43 := @Cash.Proof.cLeaf ℝ qq7 qq36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let qq44 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq36
                      let qq45 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq36
                      have qq46 := @Cash.Proof.normNeg ℝ _ qq6 qq44 qq45 (@Cash.Proof.normAtom ℝ qq7 qq6) qq43
                      have qq47 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq11) qq45
                      have qq48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) qq46 qq47
                      have qq49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq48 qq42
                      have qq50 := @Cash.Proof.cLeaf ℝ qq7 qq39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq51 := @Cash.Proof.cLeaf ℝ qq7 qq16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let qq52 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq39
                      have qq53 := @Cash.Proof.both ℝ _ qq40 qq41 qq52 qq17 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq50 qq51 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                      have qq54 := Cash.Proof.normSub _ _ _ _ _ qq34 (Cash.Proof.normNeg _ _ _ qq49 qq53) (@Cash.Proof.left0 ℝ _ qq27 qq15 _ _ _ (@Cash.Proof.right1 ℝ _ qq52 qq17 qq27 _ _ (@Cash.Proof.ajs ℝ _ qq27 qq17)
                        (@Cash.Proof.aj ℝ _ qq52 _)) (@Cash.Proof.aj ℝ _ _ qq15))
                      have qq55 := @Cash.Proof.cLeaf ℝ qq7 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq56 := @Cash.Proof.cLeaf ℝ qq7 qq39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq57 := @Cash.Proof.cLeaf ℝ qq7 qq16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq58 := @Cash.Proof.cLeaf ℝ qq7 qq26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let qq59 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq26
                      have qq60 := @Cash.Proof.both ℝ _ qq17 qq27 qq41 qq59 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq57 qq58 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                      have qq61 := Cash.Proof.both _ _ _ _ _ _ _ qq56 qq60 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                      have qq62 := Cash.Proof.both _ _ _ _ _ _ _ qq61 qq55 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                      have qq63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq7) (Cash.Proof.normNeg _ _ _ qq54 qq62) (@Cash.Proof.azl ℝ _ _)
                      have qq65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq6) qq31 (@Cash.Proof.aj ℝ qq7 qq44 qq30)
                      have qq66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq37 rfl
                      let qq67 := Cash.Proof.node qq52 qq27
                      have qq68 := @Cash.Proof.mulR ℝ _ qq44 qq30 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps)) qq52 qq27 qq67 qq66 qq25 (@Cash.Proof.aj ℝ qq7 qq52 qq27)
                      have qq69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq65 qq68
                      have qq70 := Cash.Proof.normSub _ _ _ _ _ qq69 qq20 (@Cash.Proof.azr ℝ qq7 qq67)
                      have qq71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq70 (And.left r)
                      have qq72 := @Cash.Proof.cLeaf ℝ qq7 qq26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq73 := @Cash.Proof.left1 ℝ _ qq41 qq59 qq27 Cash.Proof.z qq41 qq72 (@Cash.Proof.azr ℝ qq7 qq41)
                      have qq74 := @Cash.Proof.both ℝ _ qq40 (Cash.Proof.node qq41 qq59) qq52 qq27 Cash.Proof.z qq41 qq41 qq50 qq73 (@Cash.Proof.azl ℝ qq7 qq41)
                      have qq75 := @Cash.Proof.aj ℝ qq7 qq41 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)
                      have qq78 := fun (qq1 : ¬0 ≤ qq2 * (qq3 - qq4) - qq2 * (qq5 - qq6)) => have qq64 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq63 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
                        have qq76 := (Cash.Proof.hadd _ _ _ _ _ qq64 qq71 (Cash.Proof.left0 _ _ _ _ _ qq74 qq75) :); have qq77 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq22 qq76 (@Cash.Proof.both ℝ _ qq17 qq15 qq41 _ _ _ _ qq57 qq55
                        (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) :); (Cash.Proof.hfalse qq77 :)
                      exact Classical.byContradiction qq78)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let qq2 := k.base.a
                      let qq3 := (wing k v).b.a⁻¹
                      let qq4 := (wing k v).b.b⁻¹
                      let qq5 := (wing k u).b.a⁻¹
                      let qq6 := (wing k u).b.b⁻¹
                      have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                      let qq8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have qq9 := @Cash.Proof.epsL ℝ qq8 (Cash.Proof.pre u 1 Cash.Proof.eps)
                      have qq10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL k.r _ _ _ 1 qq9) rfl
                      have qq11 := @Cash.Proof.epsL ℝ qq8 (Cash.Proof.pre v 1 Cash.Proof.eps)
                      have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.r _ _ _ 1 qq11) rfl
                      have qq13 := Cash.Proof.mulR _ _ _ _ _ _ qq10 qq12 (@Cash.Proof.ajs ℝ _ _ _)
                      have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 k.r) (@Cash.Proof.normSub ℝ _ v u _ _ _ (@Cash.Proof.normAtom ℝ _ v) (@Cash.Proof.normNeg ℝ _ u _ _ (@Cash.Proof.normAtom ℝ _ u)
                        (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) qq13
                      let qq15 := Cash.Proof.pre k.r 1 (Cash.Proof.pre v 1 Cash.Proof.eps)
                      have qq16 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq8 qq15) rfl
                      let qq17 := Cash.Proof.pre k.r 1 (Cash.Proof.pre u 1 Cash.Proof.eps)
                      have qq18 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ qq8 qq17) rfl
                      have qq19 := Cash.Proof.mulR _ _ _ _ _ _ qq16 qq18 (@Cash.Proof.aj ℝ _ _ _)
                      have qq20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq8 4) qq14 qq19
                      let qq21 := Cash.Proof.pre qq5 1 Cash.Proof.eps
                      have qq22 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq8 qq21)
                      have qq23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq22 (@Eq.refl Bool true)
                      let qq24 := Cash.Proof.pre qq3 1 Cash.Proof.eps
                      have qq25 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq8 qq24)
                      have qq26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq25 (@Eq.refl Bool true)
                      let qq27 := Cash.Proof.pre qq2 1 qq21
                      let qq28 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq27
                      let qq29 := Cash.Proof.pre qq2 1 qq24
                      let qq30 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq29
                      have qq31 := Cash.Proof.mulR _ _ _ _ _ _ qq23 qq26 (@Cash.Proof.aj ℝ qq8 qq28 qq30)
                      have qq32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq2) (@Cash.Proof.normSub ℝ _ qq3 qq5 _ _ _ (@Cash.Proof.normAtom ℝ _ qq3) (@Cash.Proof.normNeg ℝ _ qq5 _ _ (@Cash.Proof.normAtom ℝ _ qq5)
                        (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) qq31
                      have qq33 := @Cash.Proof.cLeaf ℝ qq8 qq27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq34 := @Cash.Proof.cLeaf ℝ qq8 qq29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let qq35 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq27
                      let qq36 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq29
                      have qq37 := @Cash.Proof.both ℝ _ qq28 qq30 qq35 qq36 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq33 qq34 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                      have qq38 := Cash.Proof.normSub _ _ _ _ _ qq20 (Cash.Proof.normNeg _ _ _ qq32 qq37) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      have qq39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq38 (And.right l)
                      let qq40 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                      have qq41 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq8 qq40)
                      have qq42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq41 (@Eq.refl Bool true)
                      let qq43 := Cash.Proof.pre qq2 1 qq40
                      let qq44 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq43
                      have qq45 := Cash.Proof.mulR _ _ _ _ _ _ qq26 qq42 (@Cash.Proof.ajs ℝ qq8 qq30 qq44)
                      have qq46 := @Cash.Proof.cLeaf ℝ qq8 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let qq47 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq40
                      have qq48 := @Cash.Proof.normNeg ℝ _ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq40) qq47 (@Cash.Proof.normAtom ℝ qq8 qq4) qq46
                      have qq49 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq24) qq47
                      have qq50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq3) qq48 qq49
                      have qq51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq2) qq50 qq45
                      have qq52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq22 rfl
                      let qq53 := Cash.Proof.pre qq6 1 Cash.Proof.eps
                      have qq54 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq8 qq53)
                      have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq54 (@Eq.refl Bool true)
                      let qq56 := Cash.Proof.pre qq2 1 qq53
                      let qq57 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq56
                      have qq58 := Cash.Proof.mulR _ _ _ _ _ _ qq52 qq55 (@Cash.Proof.aj ℝ qq8 qq35 qq57)
                      have qq59 := @Cash.Proof.cLeaf ℝ qq8 qq53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let qq60 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq53
                      let qq61 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq53
                      have qq62 := @Cash.Proof.normNeg ℝ _ qq6 qq60 qq61 (@Cash.Proof.normAtom ℝ qq8 qq6) qq59
                      have qq63 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq21) qq61
                      have qq64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq5) qq62 qq63
                      have qq65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq2) qq64 qq58
                      have qq66 := @Cash.Proof.cLeaf ℝ qq8 qq27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq67 := @Cash.Proof.cLeaf ℝ qq8 qq56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let qq68 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq56
                      have qq69 := @Cash.Proof.both ℝ _ qq35 qq57 qq28 qq68 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq66 qq67 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                      have qq70 := Cash.Proof.normSub _ _ _ _ _ qq51 (Cash.Proof.normNeg _ _ _ qq65 qq69) (@Cash.Proof.left1 ℝ _ qq44 qq30 _ _ _ (@Cash.Proof.right0 ℝ _ qq28 qq68 qq30 _ _ (@Cash.Proof.ajs ℝ _ qq30 qq28)
                        (@Cash.Proof.aj ℝ _ _ qq68)) (@Cash.Proof.aj ℝ _ qq44 _))
                      have qq71 := @Cash.Proof.epsL ℝ qq8 (Cash.Proof.pre k.r 1 Cash.Proof.eps)
                      have qq72 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) qq71 rfl
                      have qq73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq8 8) (@Cash.Proof.normAtom ℝ qq8 k.r) qq72
                      have qq74 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq8 u) qq74
                      have qq76 := @Cash.Proof.ajs ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
                      have qq77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 v) qq75 qq76
                      have qq78 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (Cash.Proof.preL k.r _ _ _ 1 qq9) rfl
                      have qq79 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (Cash.Proof.preL k.r _ _ _ 1 qq11) rfl
                      have qq80 := Cash.Proof.mulR _ _ _ _ _ _ qq78 qq79 (@Cash.Proof.ajs ℝ _ _ _)
                      have qq81 := @Cash.Proof.cLeaf ℝ qq8 qq15 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                      have qq82 := @Cash.Proof.cLeaf ℝ qq8 qq17 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                      have qq83 := Cash.Proof.both _ _ _ _ _ _ _ qq81 qq82 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                      have qq84 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq73 qq77 qq80) qq83
                      let qq85 := Cash.Proof.leaf ⟨0, 8, 0⟩ qq15
                      let qq86 := Cash.Proof.node qq28 qq30
                      let qq87 := Cash.Proof.node qq68 qq85
                      have qq88 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq68 qq85) (@Cash.Proof.aj ℝ qq8 qq86 qq87)
                      let qq89 := Cash.Proof.node qq86 qq87
                      let qq90 := Cash.Proof.leaf ⟨8, 0, 0⟩ qq17
                      have qq91 := Cash.Proof.right0 _ _ _ _ _ qq88 (@Cash.Proof.aj ℝ qq8 qq89 qq90)
                      have qq92 := @Cash.Proof.aj ℝ qq8 qq44 (Cash.Proof.node qq89 qq90)
                      have qq93 := Cash.Proof.normSub _ _ _ _ _ qq70 qq84 (Cash.Proof.left1 _ _ _ _ _ qq91 qq92)
                      have qq95 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq6) qq48 (@Cash.Proof.aj ℝ qq8 qq60 qq47)
                      have qq96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 rfl
                      have qq97 := @Cash.Proof.mulR ℝ _ qq60 qq47 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps)) qq68 qq44 (Cash.Proof.node qq44 qq68) qq96 qq42 (@Cash.Proof.ajs ℝ qq8 qq68 qq44)
                      have qq98 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq2) qq95 qq97
                      have qq99 := @Cash.Proof.cLeaf ℝ qq8 qq43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq100 := @Cash.Proof.cLeaf ℝ qq8 qq56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq101 := @Cash.Proof.both ℝ _ qq44 qq68 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq43) qq57 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq99 qq100 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                      have qq102 := Cash.Proof.normSub _ _ _ _ _ qq20 (Cash.Proof.normNeg _ _ _ qq98 qq101) (@Cash.Proof.right1 ℝ _ _ qq57 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ qq57 _ _ (@Cash.Proof.ajs ℝ _ _ qq57) (@Cash.Proof.aj ℝ _ _ _))
                        (@Cash.Proof.aj ℝ _ _ _))
                      have qq103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq102 (And.right r)
                      have qq104 := @Cash.Proof.aLeaf ℝ qq8 qq17 (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                      have qq105 := @Cash.Proof.aLeaf ℝ qq8 qq15 (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                      have qq106 := Cash.Proof.both _ _ _ _ _ _ _ qq100 qq105 (@Cash.Proof.azl ℝ _ _)
                      let qq107 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq15
                      have qq108 := Cash.Proof.left1 _ _ _ _ _ qq106 (@Cash.Proof.aj ℝ qq8 qq86 qq107)
                      have qq109 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq86 qq107) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq17)
                      have qq110 := Cash.Proof.both _ _ _ _ _ _ _ qq99 (Cash.Proof.both _ _ _ _ _ _ _ qq108 qq104 qq109) (@Cash.Proof.azl ℝ _ _)
                      have qq111 := @Cash.Proof.cLeaf ℝ qq8 qq17 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                      have qq112 := @Cash.Proof.cLeaf ℝ qq8 qq29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq113 := @Cash.Proof.both ℝ _ qq35 qq36 qq28 qq30 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq66 qq112 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                      have qq114 := @Cash.Proof.cLeaf ℝ qq8 qq15 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                      have qq115 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq35 qq36) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq15) qq86 qq107 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq113 qq114 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                      have qq116 := Cash.Proof.both _ _ _ _ _ _ _ qq115 qq111 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                      have qq118 := fun (qq1 : ¬qq2 * (qq3 - qq4) - qq2 * (qq5 - qq6) ≤ 8 * k.r * (v - u)) => have qq94 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq93 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
                        have qq117 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq39 (Cash.Proof.hadd _ _ _ _ _ qq94 qq103 qq110) qq116 :); (Cash.Proof.hfalse qq117 :)
                      exact Classical.byContradiction qq118))

theorem bounds {u} (h : u ∈ Set.Icc (0:ℝ) 2) :
    k.base.p ≤ (k.wing u).p ∧
    (k.wing u).p ≤ k.base.p + 16 * k.r := by
  have i := k.increase le_rfl h.1 h.2
  rw [k.start] at i
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.p k.base)) q4
                      have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Wing.p (wing k u)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps))
                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.p (wing k u))) q5 q6
                      have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Wing.p (wing k u)) 1 Cash.Proof.eps)))
                      have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q3 q8) (And.left i)
                      have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.p (wing k u)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.p (wing k u))) q10
                      have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.p (wing k u)) 1 Cash.Proof.eps))
                      have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.p k.base)) q11 q12
                      have q16 := fun (q1 : ¬Wing.p k.base ≤ Wing.p (wing k u)) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); have q15 := (Cash.Proof.hadd _ _ _ _ _ q9 q14
                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q15 :)
                      exact Classical.byContradiction q16)
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      let q5 := Cash.Proof.pre k.r 1 Cash.Proof.eps
                      have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 k.r) q4 q6
                      have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (And.left (spread k))
                      let q9 := Cash.Proof.pre u 1 Cash.Proof.eps
                      have q10 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 u) q10
                      have q12 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                      have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) q11 q12
                      have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (And.right h)
                      have q15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q9) rfl
                      have q17 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q9)
                      have q18 := Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q15 q16 q17)
                      have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                      have q20 := Cash.Proof.preL k.r _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q9)
                      have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q20 rfl
                      have q22 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj ℝ _ _ _)
                      have q23 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q8 q18 q22
                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
                      have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 16) (@Cash.Proof.normAtom ℝ q3 k.r) q24
                      have q26 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.p k.base)) q25 (@Cash.Proof.ajs ℝ _ _ _)
                      have q27 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                      let q28 := Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps
                      have q29 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q30 := Cash.Proof.both _ _ _ _ _ _ _ q27 q29 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.p (wing k u))) (Cash.Proof.normNeg _ _ _ q26 q30) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 15⟩) (⟨0, 1, 15⟩) (@Cash.Proof.epsR ℝ q3 q28) rfl
                      let q34 := Cash.Proof.pre (Wing.p (wing k u)) 1 Cash.Proof.eps
                      have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 15⟩) (⟨1, 0, 15⟩) (@Cash.Proof.epsR ℝ q3 q34) rfl
                      have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 16, 0⟩) (⟨1, 0, 15⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                      have q37 := Cash.Proof.mulL _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj ℝ _ _ _)
                      have q38 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 15⟩ q34) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) (Cash.Proof.leaf ⟨0, 1, 15⟩ q28)
                      have q40 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
                      have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 8) (@Cash.Proof.normAtom ℝ q3 k.r) q40
                      have q42 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                      have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 u) q4 q42
                      have q44 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q20 rfl
                      have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.p (wing k u))) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.p k.base)) q29) (@Cash.Proof.aj ℝ _ _ _)
                      have q46 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q47 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q48 := Cash.Proof.both _ _ _ _ _ _ _ q46 q47 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      let q49 := Cash.Proof.pre k.r 1 q9
                      let q50 := Cash.Proof.leaf ⟨8, 0, 0⟩ q49
                      have q51 := @Cash.Proof.aj ℝ q3 q50 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28)
                      have q52 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) (Cash.Proof.node q50 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28))
                      have q53 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q41 q43 q44) (Cash.Proof.normNeg _ _ _ q45 q48) (Cash.Proof.right1 _ _ _ _ _ q51 q52)
                      have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 (And.right i)
                      have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 15⟩) (⟨0, 1, 15⟩) (@Cash.Proof.epsR ℝ q3 q34) rfl
                      have q56 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 15⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q49) rfl
                      have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 15⟩) (⟨1, 0, 15⟩) (@Cash.Proof.epsR ℝ q3 q28) rfl
                      have q58 := Cash.Proof.mulL _ _ _ _ _ _ q56 q57 (@Cash.Proof.aj ℝ _ _ _)
                      have q59 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 15⟩ q34) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q49) (Cash.Proof.leaf ⟨1, 0, 15⟩ q28))
                      have q60 := Cash.Proof.hmul _ _ _ _ _ q54 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 15⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q55 q58 q59)
                      have q63 := fun (q1 : ¬Wing.p (wing k u) ≤ Wing.p k.base + 16 * k.r) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q39 := (Cash.Proof.hmul _ _ _ _ _ q32
                        (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 15⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q37 q33 q38) :); have q61 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q39 q60 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                        (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q34 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q28 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                        (@Cash.Proof.aj ℝ _ _ _)) :); have q62 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q23 q61 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q5 _ _ rfl)
                        (@Cash.Proof.cLeaf ℝ _ q49 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q62 :)
                      exact Classical.byContradiction q63))

end Kite

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
