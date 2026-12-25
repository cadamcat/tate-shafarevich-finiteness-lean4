-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Scatter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real Stage

variable {K : Type} [Field K]

namespace Stage

variable {R : Stage K} {x y : R.A} {l : Line} {a b c H : ℝ}

/-- Bounded slopes. -/
structure Bounded (R : Stage K) (l : Line) (H : ℝ) (x : R.A) : Prop where
  lo : R.Slope l (-H) x
  hi : R.Slope (-l) (-H) x

/-- Slope label with tolerance. -/
structure Near (R : Stage K) (l : Line) (ε a : ℝ) (x : R.A) : Prop where
  lo : R.Slope l (a-ε) x
  hi : R.Slope (-l) (-(a+ε)) x

variable {ε δ : ℝ}

lemma Near.mono (h : R.Near l ε a x) (e : ε ≤ δ) : R.Near l δ a x :=
  ⟨h.lo.lower (by (set_option backward.isDefEq.respectTransparency false in
                   have q4 := fun (q1 : ¬a - δ ≤ a - ε) => have q2 : ((a - ε) : ℝ) < (a - δ) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination e + q2 : (0 : ℝ) < 0) :)
                   exact Classical.byContradiction q4)), h.hi.lower (by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q4 := fun (q1 : ¬-(a + δ) ≤ -(a + ε)) => have q2 : ((-(a + ε)) : ℝ) < (-(a + δ)) := ((not_le.mp q1) :);
                                                                           (lt_irrefl _ (by linear_combination e + q2 : (0 : ℝ) < 0) :)
                                                                         exact Classical.byContradiction q4))⟩

lemma Near.keep (h : R.Near l ε a x) (e : ε < δ) :
    R.Matches (R.box l (a-δ) (a+δ)) x x := by
  intro p
  rw [box_def,h.lo.high_eq (by (set_option backward.isDefEq.respectTransparency false in
                                have q4 := fun (q1 : ¬a - δ < a - ε) => have q2 : ((a - ε) : ℝ) ≤ (a - δ) := ((not_lt.mp q1) :); (lt_irrefl _ (by linear_combination q2 + e : (0 : ℝ) < 0) :)
                                exact Classical.byContradiction q4)),h.hi.high_zero (by (set_option backward.isDefEq.respectTransparency false in
                                                                                         have q4 := fun (q1 : ¬- -(a + ε) < a + δ) => have q2 : ((a + δ) : ℝ) ≤ (- -(a + ε)) := ((not_lt.mp q1) :);
                                                                                           (lt_irrefl _ (by linear_combination q2 + e : (0 : ℝ) < 0) :)
                                                                                         exact Classical.byContradiction q4)),sub_zero]

lemma Near.flip (h : R.Near l ε a x) : R.Near (-l) ε (-a) x :=
  ⟨h.hi.lower (by (set_option backward.isDefEq.respectTransparency false in
                   have q4 := fun (q1 : ¬-a - ε ≤ -(a + ε)) => have q2 : ((-(a + ε)) : ℝ) < (-a - ε) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 : (0 : ℝ) < 0) :)
                   exact Classical.byContradiction q4)),by rw [neg_neg]; exact h.lo.lower (by (set_option backward.isDefEq.respectTransparency false in
                                                                                               have q4 := fun (q1 : ¬-(-a + ε) ≤ a - ε) => have q2 : ((a - ε) : ℝ) < (-(-a + ε)) := ((not_le.mp q1) :);
                                                                                                 (lt_irrefl _ (by linear_combination q2 : (0 : ℝ) < 0) :)
                                                                                               exact Classical.byContradiction q4))⟩

lemma Near.clip (h : R.Near l ε a x) (hs : R.Slope l b x) (he : 0 ≤ ε) :
    R.Near l ε (max a b) x := by
  rcases le_total b a with e|e
  · rwa [max_eq_left e]
  exact ⟨hs.lower (by (set_option backward.isDefEq.respectTransparency false in
                       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                       let q4 := Cash.Proof.pre (max a b) 1 Cash.Proof.eps
                       have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (max a b)) q5
                       let q7 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
                       have q8 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) q7
                       have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q6 q8
                       have q11 := fun (q2 : max a b = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 q2
                       have q14 := fun (q12 : max a b = b) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ b _ _ q7 _ (@Cash.Proof.normAtom ℝ _ b) q6 (@Cash.Proof.ajs ℝ _ _ q7)) q12
                       have q15 := And.right (And.right (@Cash.Rules.max_rule ℝ q3 a b))
                       have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                       have q18 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                       have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q17 q18
                       have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 he
                       have q21 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q21
                       have q23 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                       have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q22 q23
                       have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 e
                       have q26 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q26
                       have q28 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q28
                       have q30 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                       have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (max a b)) q29 q30
                       have q32 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                       have q42 := fun (q1 : ¬max a b - ε ≤ b) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q31 q27 q32) (Cash.Proof.negLE _ _ _ q1) :);
                         have q34 := (Cash.Proof.hadd _ _ _ _ _ q25 q33 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q26 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q37 := (fun
                         (q16 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)))) => have q35 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q34 q16
                         (@Cash.Proof.both ℝ _ _ _ q7 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q7 _ _ q5 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :);
                         have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q35 q28 :); (Cash.Proof.hfalse q36 :) :); have q41 := (fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q7 (Cash.Proof.leaf ⟨1, 0, 0⟩
                         (Cash.Proof.pre b 1 Cash.Proof.eps)))) => have q39 := (Cash.Proof.hadd _ _ _ _ _ q38 q33 (@Cash.Proof.both ℝ _ q7 _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q7 _ _ (@Cash.Proof.cLeaf ℝ _ q4 _ _ rfl)
                         (@Cash.Proof.azr ℝ _ _)) q26 (@Cash.Proof.azr ℝ _ _)) :); have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q39 q28 :); (Cash.Proof.hfalse q40 :) :); (Or.elim (Or.imp q11 q14 q15) q37 q41 :)
                       exact Classical.byContradiction q42)),h.hi.lower (by (set_option backward.isDefEq.respectTransparency false in
                                                                             have q2 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) a b
                                                                             have q6 := fun (q1 : ¬-(max a b + ε) ≤ -(a + ε)) => have q3 : (a : ℝ) ≤ (max a b) := ((And.left q2) :);
                                                                               have q4 : ((-(a + ε)) : ℝ) < (-(max a b + ε)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + q4 : (0 : ℝ) < 0) :)
                                                                             exact Classical.byContradiction q6))⟩

lemma Matches.keep (h : R.Matches (R.box l a b) x y) {m} (e : m.Compatible l)
    (hx : R.Slope m c x) : R.Slope m c y := by
  intro p; rw [h p]; exact (hx p).box (mark_safe e) _ _

end Stage

/-- Uniform slope bins. -/
structure Mesh where
  step : ℝ
  rad : ℝ
  pos : 0 < step
  room : step ≤ rad

namespace Mesh

variable (m : Mesh)

def n : ℤ := ⌈m.rad / m.step⌉ + 1

def tick (i : ℤ) := i * m.step

lemma tick_mono : Monotone m.tick := by
  intro _ _ e
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q3 := @Cash.Proof.sendCmp ℝ q2 ℤ (Cash.embeddingInt ℝ) Cash.Proof.Kind.ge qi1 qi2 e
   have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Int.cast qi1) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast qi1)) q4
   have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Int.cast qi2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Int.cast qi1) 1 Cash.Proof.eps))
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast qi2)) q5 q6
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m.step 1 Cash.Proof.eps))
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.step) q8 q9
   have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 (pos m)
   have q12 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Int.cast qi1) 1 Cash.Proof.eps)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR m.step _ _ _ 1 q12) rfl
   have q14 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre m.step 1 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Int.cast qi2) _ _ _ 1 q14) rfl
   have q16 := Cash.Proof.mulL _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj ℝ _ _ _)
   have q17 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q7 q3) q11 q16
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR m.step _ _ _ 1 q12) rfl
   have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast qi1)) (@Cash.Proof.normAtom ℝ q2 m.step) q18
   have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Int.cast qi2) 1 (Cash.Proof.pre m.step 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast qi2)) (@Cash.Proof.normAtom ℝ q2 m.step) q15) q20
   have q22 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m.step 1 (Cash.Proof.pre (Int.cast qi1) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Int.cast qi2) 1 (Cash.Proof.pre m.step 1 Cash.Proof.eps)))
   have q25 := fun (q1 : ¬tick m qi1 ≤ tick m qi2) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q21 q22) (Cash.Proof.negLE _ _ _ q1) :);
     have q24 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q17 q23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q20 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q24 :)
   exact Classical.byContradiction q25)

lemma tick_add (i : ℤ) : m.tick (i+1) = m.tick i + m.step := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := tick m (i + 1)
   let q3 := tick m i + m.step
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre m.step 1 Cash.Proof.eps)
   have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Int.cast i) _ _ _ 1 q6) rfl
   have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Int.cast i)) (@Cash.Proof.normAtom ℝ q5 m.step) q7
   have q9 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normAtom ℝ q5 m.step) (@Cash.Proof.ajs ℝ _ _ _)
   have q10 := Eq.trans (@Cash.Rules.castIntAdd ℝ q5 i 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Int.cast i)) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNum ℝ _ 1) (@Cash.Proof.normNat ℝ _ 1)) (@Cash.Proof.ajs ℝ _ _ _))
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
   have q12 := Cash.Proof.mulL _ _ _ _ _ _ q11 q7 (@Cash.Proof.aj ℝ _ _ _)
   have q13 := Cash.Proof.normMul _ _ _ _ _ q10 (@Cash.Proof.normAtom ℝ q5 m.step) q12
   have q14 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre m.step 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Int.cast i) 1 (Cash.Proof.pre m.step 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q17 := Cash.Proof.normSub q3 _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q13 q16) q16
   have q18 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q17 q4
   have q21 := fun (q19 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ q13 (@Cash.Proof.normNeg ℝ _ q3 _ _ q9 q16) q16) q19
   have q23 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q24 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q23
   have q26 := fun (q22 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q25 := (Cash.Proof.hadd _ _ _ _ _ q22 q24 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q25 :)
   have q29 := fun (q1 : ¬q2 = q3) => have q27 := (Or.resolve_left (Or.imp q18 q21 (Cash.Proof.neCases _ _ _ q1)) q26 :); have q28 := (Cash.Proof.hadd _ _ _ _ _ q27 (@Cash.Proof.hz ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :);
     (Cash.Proof.hfalse q28 :)
   exact Classical.byContradiction q29)

set_option maxHeartbeats 4000000 in
lemma edges :
    m.tick (-m.n) < -m.rad ∧ m.rad < m.tick m.n ∧ m.tick m.n ≤ 3*m.rad := by
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q4 := Cash.Proof.pre m.step 1 Cash.Proof.eps
     have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 m.step) q5
     let q7 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
     have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q6 (@Cash.Proof.azl ℝ q3 q7)
     have q10 := fun (q2 : m.step = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q8 q2
     let q12 := Cash.Proof.pre m.step⁻¹ 1 Cash.Proof.eps
     have q13 := Cash.Proof.preL m.step _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q12)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
     have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 m.step) (@Cash.Proof.normAtom ℝ q3 (m.step⁻¹)) q14
     let q16 := Cash.Proof.pre m.step 1 q12
     have q17 := @Cash.Proof.cLeaf ℝ q3 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q15 q17) (@Cash.Proof.aj ℝ _ _ _)
     have q20 := fun (q11 : m.step * m.step⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 q11
     have q21 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 m.step))
     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q24 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
     have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 m.step) q23 q24
     have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (pos m)
     have q27 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q29 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.eq q7) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q22 q26 q27)
     have q30 := Or.resolve_left (Or.imp q10 q20 (And.right (And.right q21))) q29
     let q31 := Cash.Proof.pre m.rad 1 Cash.Proof.eps
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q31) rfl
     have q33 := @Cash.Proof.preR ℝ _ m.rad q16 Cash.Proof.eps q16 1 (@Cash.Proof.epsR ℝ q3 q16)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 (@Eq.refl Bool true)
     let q35 := Cash.Proof.pre m.rad 1 q16
     let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
     have q37 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q36
     have q38 := Cash.Proof.heqMul _ _ _ q30 (Cash.Proof.mulL _ _ _ _ _ _ q32 q34 q37)
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q35) (@Eq.refl Bool true)
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q31) rfl
     have q41 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
     have q42 := Cash.Proof.heqMul _ _ _ q38 (Cash.Proof.mulL _ _ _ _ _ _ q39 q40 q41)
     let q43 := m.rad / m.step
     let q44 : ℝ := Int.cast ⌈q43⌉
     have q45 := Cash.Proof.preL m.rad _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q12)
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
     have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 m.rad) (@Cash.Proof.normAtom ℝ q3 (m.step⁻¹)) q46
     have q48 := Eq.trans (@Cash.Rules.div_rule ℝ q3 m.rad m.step) q47
     have q49 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre m.rad 1 q12) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q44) (Cash.Proof.normNeg _ _ _ q48 q49) (@Cash.Proof.aj ℝ _ _ _)
     have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 (And.left (Cash.Rules.realCeil q43))
     have q52 := Cash.Proof.preR m.step _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q12)
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL m.rad _ _ _ 1 q52) (@Eq.refl Bool true)
     have q54 := Cash.Proof.preL q44 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q4)
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
     let q56 := Cash.Proof.pre q44 1 q4
     have q57 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) q36
     have q58 := Cash.Proof.hmul _ _ _ _ _ q51 q26 (Cash.Proof.mulL _ _ _ _ _ _ q55 q53 q57)
     have q59 := Eq.trans (@Cash.Rules.castIntAdd ℝ q3 ⌈q43⌉ 1) (@Cash.Proof.normAdd ℝ _ q44 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q44) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNum ℝ _ 1) (@Cash.Proof.normNat ℝ _ 1)) (@Cash.Proof.ajs ℝ _ _ _))
     have q60 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q61 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q44 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q62 := Cash.Proof.both _ _ _ _ _ _ _ q60 q61 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q63 := Eq.trans (@Cash.Rules.castIntNeg ℝ q3 (n m)) (Cash.Proof.normNeg _ _ _ q59 q62)
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q54 rfl
     have q66 := @Cash.Proof.aj ℝ q3 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
     have q67 := Cash.Proof.normMul _ _ _ _ _ q63 (@Cash.Proof.normAtom ℝ q3 m.step) (Cash.Proof.mulL _ _ _ _ _ _ q64 q65 q66)
     have q68 := @Cash.Proof.cLeaf ℝ q3 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 m.rad) q68
     have q70 := @Cash.Proof.cLeaf ℝ q3 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q71 := Cash.Proof.normSub _ _ _ _ _ q67 (Cash.Proof.normNeg _ _ _ q69 q70) (@Cash.Proof.aj ℝ _ _ _)
     have q73 := @Cash.Proof.cLeaf ℝ q3 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q74 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56) Cash.Proof.z q36 q73 (@Cash.Proof.azl ℝ q3 q36)
     have q75 := Cash.Proof.right1 _ _ _ _ _ q74 (@Cash.Proof.aj ℝ q3 q7 q36)
     have q76 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q7 q36) (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
     have q80 := fun (q1 : ¬tick m (-n m) < -m.rad) => have q72 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q71 (Cash.Proof.negLT _ _ _ q1) :); have q77 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q58 q72
       (Cash.Proof.right0 _ _ _ _ _ q75 q76) :); have q78 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q26 q77 (@Cash.Proof.right0 ℝ _ _ _ _ q36 _ (@Cash.Proof.right0 ℝ _ q7 q36 _ _ q36 q5 (@Cash.Proof.azl ℝ q3 q36))
       (@Cash.Proof.aj ℝ _ q36 _)) :); have q79 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q78 (@Cash.Proof.both ℝ _ _ _ q36 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q35 _ _ (@Eq.refl Bool true)) q70 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q79 :)
     exact Classical.byContradiction q80)
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q3 := m.rad / m.step
     let q4 : ℝ := Int.cast ⌈q3⌉
     let q5 := Cash.Proof.pre m.step⁻¹ 1 Cash.Proof.eps
     have q6 := Cash.Proof.preL m.rad _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q5)
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.rad) (@Cash.Proof.normAtom ℝ q2 (m.step⁻¹)) q7
     have q9 := Eq.trans (@Cash.Rules.div_rule ℝ q2 m.rad m.step) q8
     let q10 := Cash.Proof.pre m.rad 1 q5
     have q11 := @Cash.Proof.cLeaf ℝ q2 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) (Cash.Proof.normNeg _ _ _ q9 q11) (@Cash.Proof.ajs ℝ _ _ _)
     have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left (Cash.Rules.realCeil q3))
     have q14 := Eq.trans (@Cash.Rules.castIntAdd ℝ q2 ⌈q3⌉ 1) (@Cash.Proof.normAdd ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNum ℝ _ 1) (@Cash.Proof.normNat ℝ _ 1)) (@Cash.Proof.ajs ℝ _ _ _))
     let q15 := Cash.Proof.pre m.step 1 Cash.Proof.eps
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q15) rfl
     have q17 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q15)
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
     let q19 := Cash.Proof.pre q4 1 q15
     have q20 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
     have q21 := Cash.Proof.normMul _ _ _ _ _ q14 (@Cash.Proof.normAtom ℝ q2 m.step) (Cash.Proof.mulL _ _ _ _ _ _ q16 q18 q20)
     have q22 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := @Cash.Proof.cLeaf ℝ q2 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
     have q25 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) Cash.Proof.z Cash.Proof.z Cash.Proof.z q22 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q26 := Cash.Proof.normNeg (Int.cast (n m) * m.step) _ _ q21 q25
     have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.rad) q26 (@Cash.Proof.right0 ℝ _ q24 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q24) (@Cash.Proof.aj ℝ _ _ _))
     have q31 := fun (q29 : 0 < m.step⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (m.step⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
       (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q29
     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 m.step) q22
     have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q33 (@Cash.Proof.azl ℝ q2 q24)
     have q36 := fun (q32 : m.step ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 q32
     have q37 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 m.step))
     have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q40 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
     have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.step) q39 q40
     have q42 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 (pos m)
     have q43 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q45 := fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.ge q24) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q38 q42 q43)
     have q46 := Or.resolve_right (Or.imp q31 q36 (And.left q37)) q45
     have q47 := Cash.Proof.preL m.step _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q5)
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q47 rfl
     let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q50 := Cash.Proof.pre m.step 1 q5
     let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
     have q52 := Cash.Proof.mulL _ _ _ _ _ _ q7 q48 (@Cash.Proof.ajs ℝ q2 q49 q51)
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q47) (@Eq.refl Bool true)
     let q54 := Cash.Proof.pre q4 1 q50
     let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
     have q56 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node q51 q49) q55
     have q61 := fun (q59 : m.step = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q34 q59
     have q63 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q51
     have q64 := @Cash.Proof.cLeaf ℝ q2 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
     have q66 := @Cash.Proof.normMul ℝ _ m.step (m.step⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (@Cash.Proof.normAtom ℝ q2 m.step) (@Cash.Proof.normAtom ℝ q2 (m.step⁻¹)) q65
     have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q66 q64) q63
     have q69 := fun (q62 : m.step * m.step⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q67 q62
     have q72 := fun (q70 : Cash.Proof.Holds Cash.Proof.Kind.eq q24) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q70 q42 q43)
     have q73 := Or.resolve_left (Or.imp q61 q69 (And.right (And.right q37))) q72
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q50) (@Eq.refl Bool true)
     have q76 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q50)
     have q77 := Cash.Proof.heqMul _ _ _ q73 (Cash.Proof.mulL _ _ _ _ _ _ q74 q75 q76)
     let q78 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q78) (@Eq.refl Bool true)
     have q80 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q50)
     have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q80 (@Eq.refl Bool true)
     have q82 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) q55
     have q83 := Cash.Proof.heqMul _ _ _ q73 (Cash.Proof.mulL _ _ _ _ _ _ q79 q81 q82)
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q54) (@Eq.refl Bool true)
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q78) (@Eq.refl Bool true)
     have q86 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) (Cash.Proof.leaf ⟨0, 1, 0⟩ q78)
     have q87 := Cash.Proof.heqMul _ _ _ q83 (Cash.Proof.mulL _ _ _ _ _ _ q84 q85 q86)
     have q88 := Cash.Proof.hadd _ _ _ _ _ q77 q87 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q91 := fun (q1 : ¬m.rad < tick m (n m)) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (Cash.Proof.negLT _ _ _ q1) :); have q57 := (Cash.Proof.hmul _ _ _ _ _ q28 q46 (Cash.Proof.mulL _ _ _ _ _ _ q52 q53 q56) :);
       have q58 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q57 (@Cash.Proof.right0 ℝ _ q55 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q55) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q89 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q58 q88 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q55 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q51 q49 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q50 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ q49 _)
       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q89 (@Cash.Proof.both ℝ _ _ _ q49 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.cLeaf ℝ _ q78 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q90 :)
     exact Classical.byContradiction q91)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q4 := Cash.Proof.pre m.step 1 Cash.Proof.eps
   have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 m.step) q5
   let q7 := Cash.Proof.pre m.rad 1 Cash.Proof.eps
   let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
   have q9 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q8
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 m.rad) q6 q9
   have q11 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q10 (room m)
   let q12 := m.rad / m.step
   have q13 := Eq.trans (@Cash.Rules.castIntAdd ℝ q3 ⌈q12⌉ 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNum ℝ _ 1) (@Cash.Proof.normNat ℝ _ 1)) (@Cash.Proof.ajs ℝ _ _ _))
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
   let q15 : ℝ := Int.cast ⌈q12⌉
   have q16 := Cash.Proof.preL q15 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q4)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
   let q19 := Cash.Proof.pre q15 1 q4
   have q20 := @Cash.Proof.aj ℝ q3 q18 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
   have q21 := Cash.Proof.normMul _ _ _ _ _ q13 (@Cash.Proof.normAtom ℝ q3 m.step) (Cash.Proof.mulL _ _ _ _ _ _ q14 q17 q20)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q7) rfl
   have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 3) (@Cash.Proof.normAtom ℝ q3 m.rad) q22
   have q24 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q25 := Cash.Proof.normSub (Int.cast (n m) * m.step) _ _ _ _ q21 (Cash.Proof.normNeg _ _ _ q23 q24) (@Cash.Proof.aj ℝ _ _ _)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q19) (@Eq.refl Bool true)
   let q30 := Cash.Proof.leaf ⟨1, 0, 1⟩ q4
   let q31 := Cash.Proof.leaf ⟨1, 0, 1⟩ q19
   have q32 := Cash.Proof.mulL _ _ _ _ _ _ q28 q29 (@Cash.Proof.aj ℝ q3 q30 q31)
   let q33 := Cash.Proof.leaf ⟨0, 3, 1⟩ q7
   have q34 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q30 q31) q33
   let q36 := Cash.Proof.pre m.step⁻¹ 1 Cash.Proof.eps
   have q37 := Cash.Proof.preL m.rad _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q36)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
   have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 m.rad) (@Cash.Proof.normAtom ℝ q3 (m.step⁻¹)) q38
   have q40 := Eq.trans (@Cash.Rules.div_rule ℝ q3 m.rad m.step) q39
   have q41 := Cash.Proof.normAdd _ _ _ _ _ q40 (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.ajs ℝ _ _ _)
   let q42 := Cash.Proof.pre q15 1 Cash.Proof.eps
   have q43 := @Cash.Proof.cLeaf ℝ q3 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q15) q43
   let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m.rad 1 q36)
   let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
   have q47 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q46 q45)
   have q48 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q45 q46) q47
   have q49 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q41 q44 q48) (And.right (Cash.Rules.realCeil q12))
   have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 m.step) q50 (@Cash.Proof.azr ℝ q3 q18)
   have q52 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q51 (pos m)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q16 rfl
   have q54 := Cash.Proof.preR m.step _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q36)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m.rad _ _ _ 1 q54) (@Eq.refl Bool true)
   let q56 := Cash.Proof.pre m.step 1 q36
   let q57 := Cash.Proof.pre m.rad 1 q56
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q59 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q58
   have q60 := Cash.Proof.mulL _ _ _ _ _ _ q14 (Cash.Proof.mulL _ _ _ _ _ _ q53 q55 q59) (@Cash.Proof.aj ℝ _ q18 _)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q19) rfl
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q57) (@Eq.refl Bool true)
   let q63 := Cash.Proof.leaf ⟨0, 1, 1⟩ q19
   let q64 := Cash.Proof.leaf ⟨1, 0, 1⟩ q57
   have q65 := Cash.Proof.mulL _ _ _ _ _ _ q61 q62 (@Cash.Proof.aj ℝ q3 q63 q64)
   let q66 := Cash.Proof.node q63 q64
   have q67 := Cash.Proof.mulL _ _ _ _ _ _ q28 q65 (@Cash.Proof.aj ℝ q3 q30 q66)
   have q68 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q49 q52 q60) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q67
   have q69 := @Cash.Proof.aLeaf ℝ q3 q4 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q70 := @Cash.Proof.cLeaf ℝ q3 q19 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q71 := @Cash.Proof.right0 ℝ _ q63 q64 q31 Cash.Proof.z q64 q70 (@Cash.Proof.azl ℝ q3 q64)
   let q72 := Cash.Proof.node q18 q64
   have q73 := @Cash.Proof.both ℝ _ q30 q31 q30 q66 q18 q64 q72 q69 q71 (@Cash.Proof.aj ℝ q3 q18 q64)
   have q74 := Cash.Proof.left0 _ _ _ _ _ q73 (@Cash.Proof.aj ℝ q3 q72 q33)
   have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q6 (@Cash.Proof.azl ℝ q3 q8)
   have q79 := fun (q76 : m.step = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q77 q76
   have q81 := @Cash.Proof.cLeaf ℝ q3 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := Cash.Proof.preL m.step _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q36)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
   have q84 := @Cash.Proof.normMul ℝ _ m.step (m.step⁻¹) q18 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) (@Cash.Proof.normAtom ℝ q3 m.step) (@Cash.Proof.normAtom ℝ q3 (m.step⁻¹)) q83
   have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q84 q81) (@Cash.Proof.aj ℝ _ _ _)
   have q87 := fun (q80 : m.step * m.step⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q85 q80
   have q88 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 m.step))
   have q90 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := fun (q89 : Cash.Proof.Holds Cash.Proof.Kind.eq q8) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q89 q52 q90)
   have q93 := Or.resolve_left (Or.imp q79 q87 (And.right (And.right q88))) q92
   have q94 := Cash.Proof.preB m.step _ _ _ 1 1 (@Cash.Proof.epsR ℝ q3 q36)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q94 rfl
   let q96 := Cash.Proof.pre m.step 2 q36
   let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q96
   have q98 := Cash.Proof.mulL _ _ _ _ _ _ q14 q95 (@Cash.Proof.aj ℝ q3 q18 q97)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q96) (@Eq.refl Bool true)
   have q100 := @Cash.Proof.aj ℝ q3 q30 (Cash.Proof.leaf ⟨0, 1, 1⟩ q96)
   have q101 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q93 q98) (Cash.Proof.mulL _ _ _ _ _ _ q28 q99 q100)
   have q102 := @Cash.Proof.preR ℝ _ m.rad q56 Cash.Proof.eps q56 1 (@Cash.Proof.epsR ℝ q3 q56)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q102 (@Eq.refl Bool true)
   let q104 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q105 := @Cash.Proof.mulR ℝ _ q18 q104 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56) q97 q58 (Cash.Proof.node q58 q97) q95 q103 (@Cash.Proof.ajs ℝ q3 q97 q58)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 q7) rfl
   have q107 := Cash.Proof.mulR _ _ _ _ _ _ q14 q106 (@Cash.Proof.aj ℝ q3 q18 q104)
   have q108 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q18 q58) (Cash.Proof.node q104 q97)
   have q109 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q18 q58) (@Cash.Proof.aj ℝ q3 q104 q97) q108
   have q110 := Cash.Proof.heqMul _ _ _ q93 (Cash.Proof.mulL _ _ _ _ _ _ q107 q105 q109)
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q57) rfl
   let q113 := Cash.Proof.leaf ⟨0, 1, 1⟩ q57
   have q114 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ q4) q113
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q96) rfl
   let q117 := Cash.Proof.leaf ⟨1, 0, 1⟩ q7
   let q118 := Cash.Proof.leaf ⟨1, 0, 1⟩ q96
   have q119 := Cash.Proof.mulL _ _ _ _ _ _ q115 q116 (@Cash.Proof.aj ℝ q3 q117 q118)
   have q120 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q4) q113) (Cash.Proof.node q117 q118)
   have q121 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q111 q112 q114) q119 q120
   have q122 := Cash.Proof.hadd _ _ _ _ _ q101 (Cash.Proof.heqMul _ _ _ q110 q121) (@Cash.Proof.both ℝ _ q30 _ _ _ q113 q117 _ (@Cash.Proof.right0 ℝ _ _ q113 q30 _ q113 (@Cash.Proof.cLeaf ℝ _ q4 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ q113)) (@Cash.Proof.right1 ℝ _ q117 q118 _ _ q117 (@Cash.Proof.cLeaf ℝ _ q96 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q117)) (@Cash.Proof.aj ℝ _ q113 q117))
   have q123 := @Cash.Proof.cLeaf ℝ q3 q57 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q124 := @Cash.Proof.left1 ℝ _ q18 q64 q113 Cash.Proof.z q18 q123 (@Cash.Proof.azr ℝ q3 q18)
   have q125 := @Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 3, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) rfl
   have q126 := @Cash.Proof.both ℝ _ q72 q33 q113 q117 q18 q104 (Cash.Proof.node q18 q104) q124 q125 (@Cash.Proof.aj ℝ q3 q18 q104)
   have q128 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q129 := Cash.Proof.both _ _ _ _ _ _ _ q90 q128 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q131 := fun (q1 : ¬tick m (n m) ≤ 3 * m.rad) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.negLE _ _ _ q1) :); have q35 := (Cash.Proof.hmul _ _ _ _ _ q26 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q32 q27 q34) :); have q75 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q35 q68 q74 :); have q127 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q75 q122 q126 :);
     have q130 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q127 q129 :); (Cash.Proof.hfalse q130 :)
   exact Classical.byContradiction q131)

lemma length : -m.n < m.n := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q3 := Cash.Proof.pre m.step 1 Cash.Proof.eps
   have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 m.step) q4
   let q6 := Cash.Proof.leaf ⟨0, 1, 0⟩ q3
   have q7 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m.rad 1 Cash.Proof.eps)) q6
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.rad) q5 q7
   have q9 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q8 (room m)
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q11 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.step) q10 q11
   have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (pos m)
   have q14 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q15 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m.rad 1 Cash.Proof.eps))
   have q16 := Cash.Proof.hadd _ _ _ _ _ q9 q13 (Cash.Proof.left1 _ _ _ _ _ q14 q15)
   have q19 := fun (q17 : 0 < m.step⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
     (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q17
   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 (@Cash.Proof.azl ℝ q2 q6)
   have q23 := fun (q20 : m.step ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 q20
   have q24 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 m.step))
   have q27 := fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.ge q6) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q25 q13 q14)
   have q28 := Or.resolve_right (Or.imp q19 q23 (And.left q24)) q27
   have q29 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre m.step⁻¹ 1 Cash.Proof.eps)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m.rad _ _ _ 1 q29) rfl
   have q31 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q16 q28 q30
   let q32 := m.rad / m.step
   let q33 := ⌈q32⌉
   have q34 := Eq.trans (@Cash.Rules.div_rule ℝ q2 m.rad m.step) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.rad) (@Cash.Proof.normAtom ℝ _ _) q30)
   have q35 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre m.rad 1 (Cash.Proof.pre m.step⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast q33)) (Cash.Proof.normNeg _ _ _ q34 q35) (@Cash.Proof.ajs ℝ _ _ _)
   have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 (And.left (Cash.Rules.realCeil q32))
   have q38 := Eq.trans (@Cash.Rules.castIntAdd ℝ q2 q33 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast q33)) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNum ℝ _ 1) (@Cash.Proof.normNat ℝ _ 1))
     (@Cash.Proof.ajs ℝ _ _ _))
   have q39 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q40 : ℝ := Cash.Proof.pre (Int.cast q33) 1 Cash.Proof.eps
   have q41 := @Cash.Proof.cLeaf ℝ q2 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := Cash.Proof.both _ _ _ _ _ _ _ q39 q41 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q43 := Eq.trans (@Cash.Rules.castIntNeg ℝ q2 (n m)) (Cash.Proof.normNeg _ _ _ q38 q42)
   have q44 := Eq.trans (@Cash.Rules.castIntAdd ℝ q2 q33 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast q33)) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNum ℝ _ 1) (@Cash.Proof.normNat ℝ _ 1))
     (@Cash.Proof.ajs ℝ _ _ _))
   have q45 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q46 := @Cash.Proof.aLeaf ℝ q2 q40 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q47 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q40)
   have q48 := Cash.Proof.normSub _ _ _ _ _ q43 (Cash.Proof.normNeg _ _ _ q44 q42) (Cash.Proof.both _ _ _ _ _ _ _ q45 q46 q47)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q40) (@Eq.refl Bool true)
   have q52 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
   have q57 := fun (q1 : ¬-n m < n m) => have q49 := (@Cash.Proof.sendCmp ℝ q2 ℤ (Cash.embeddingInt ℝ) Cash.Proof.Kind.ge (n m) (-n m) (Cash.Proof.negLT _ _ _ q1) :); have q53 := (Cash.Proof.hmul _ _ _ _ _
     (Cash.Proof.certify _ _ _ _ q48 q49) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q50 q51 q52) :); have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q37 q53 (@Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q41 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q54 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q39
     (@Cash.Proof.azl ℝ _ _)) :); have q56 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q31 q55 q35 :); (Cash.Proof.hfalse q56 :)
   exact Classical.byContradiction q57)

abbrev I := ↥(Finset.Ico (-m.n) m.n)

lemma size : (Fintype.card m.I : ℝ) = m.n - (-m.n : ℤ) := by
  rw [Fintype.card_coe, Int.card_Ico]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := -n m
   let q3 := n m - q2
   let q4 : ℝ := Nat.cast (Int.toNat q3)
   let q5 : ℝ := Int.cast (n m) - Int.cast q2
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q8 : ℝ := Int.cast q3
   let q9 := max q8 0
   let q10 : ℝ := Cash.Proof.pre (Int.cast (n m)) 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNeg ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Int.cast (n m))) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))) q11
   have q13 := @Cash.Proof.aLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Int.cast (n m))) q12 q13
   have q15 := Eq.trans (@Cash.Rules.castIntSub ℝ q7 (n m) q2) q14
   let q16 := Cash.Proof.pre q9 1 Cash.Proof.eps
   have q17 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q9) q17
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   have q20 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ q10) q19
   have q22 := fun (q6 : q9 = q8) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q18 q20) q6
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q18 (@Cash.Proof.azl ℝ q7 q19)
   have q26 := fun (q23 : q9 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q24 q23
   have q27 := And.right (And.right (@Cash.Rules.max_rule ℝ q7 q8 0))
   let q29 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q10) q19
   have q31 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNeg ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Int.cast (n m))) (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl))) q11
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Int.cast (n m))) q31 q13
   have q33 := Cash.Proof.normSub _ _ _ _ _ q32 (@Cash.Proof.normNeg ℝ _ q4 _ q19 (@Eq.trans ℝ q4 q9 _ (@Cash.Rules.castIntToNat ℝ _ q3) (@Cash.Proof.normAtom ℝ q7 q9)) q17) q20
   have q34 := fun (q30 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q5) => Cash.Proof.certify _ _ _ _ q33 q30
   have q36 := Eq.trans (@Cash.Rules.castIntToNat ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 q9)
   have q37 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q39 := @Cash.Proof.ajs ℝ q7 q38 (Cash.Proof.leaf ⟨0, 2, 0⟩ q10)
   have q40 := Cash.Proof.normSub _ _ _ _ _ q36 (Cash.Proof.normNeg _ _ _ q32 q37) q39
   have q41 := fun (q35 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q4) => Cash.Proof.certify _ _ _ _ q40 q35
   have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q9 q8 q38 _ _ (@Cash.Proof.normAtom ℝ q7 q9) (@Cash.Proof.normNeg ℝ _ q8 _ _ q15 q37) q39) (And.left (@Cash.Rules.max_rule ℝ q7 q8 0))
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q16) (@Eq.refl Bool true)
   have q46 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 1⟩ q16)
   have q47 := Cash.Proof.hmul _ _ _ _ _ q43 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q16) rfl
   have q50 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ q10) q38
   have q51 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q47 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q48 q49 q50)
   have q53 := fun (q42 : Cash.Proof.Holds Cash.Proof.Kind.gt q29) => have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q42 q51 (@Cash.Proof.both ℝ _ _ q19 _ q38 _ _ _ q37 (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q52 :)
   have q59 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (Int.cast (n m))) q59
   have q61 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q62 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (Eq.trans (@Cash.Rules.castIntNeg ℝ q7 (n m)) q60) (@Cash.Proof.normOne ℝ q7) q61
   have q63 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := Cash.Proof.both _ _ _ _ _ _ _ q63 q11 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q65 := Cash.Proof.normNeg (Cash.Proof.node (Int.cast q2) Cash.Proof.eps) _ _ q62 q64
   have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Int.cast (n m))) q65 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q13 (@Cash.Proof.aj ℝ _ _ _))
   have q67 := @Cash.Proof.sendGap ℝ q7 ℤ (Cash.embeddingInt ℝ) q2 (n m) rfl (length m)
   have q68 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q66 q67) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q63 (@Cash.Proof.azl ℝ _ _))
   have q70 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := fun (q1 : ¬q4 = q5) => have q54 := (Or.resolve_left (Or.imp q34 q41 (Cash.Proof.neCases _ _ _ q1)) q53 :); have q55 := (Cash.Proof.hmul _ _ _ _ _ q54 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46) :); have q56 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q55 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q48 q49 q50) :); have q58 := (fun
     (q28 : Cash.Proof.Holds Cash.Proof.Kind.eq q29) => have q57 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q28 q56 (@Cash.Proof.both ℝ _ _ q19 _ q38 _ _ _ q37 (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q57 :) :); have q69 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q68 q54 (@Cash.Proof.right0 ℝ _ _ q38 _ _ q38 q37 (@Cash.Proof.azl ℝ _ q38)) :);
     have q71 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q22 q26 q27) q58) q69 q70 :); (Cash.Proof.hfalse q71 :)
   exact Classical.byContradiction q72)

lemma short : Fintype.card m.I ≤ 6 * (m.rad / m.step) := by
  rw [m.size]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
   let q3 := m.rad / m.step
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre m.step⁻¹ 1 Cash.Proof.eps
   have q6 := Cash.Proof.preL m.rad _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
   have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
   have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 m.rad) (@Cash.Proof.normAtom ℝ q4 (m.step⁻¹)) q7
   have q9 := Eq.trans (@Cash.Rules.div_rule ℝ q4 m.rad m.step) q8
   have q10 := Cash.Proof.normAdd _ _ _ _ _ q9 (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.ajs ℝ _ _ _)
   let q11 := ⌈q3⌉
   let q12 : ℝ := Cash.Proof.pre (Int.cast q11) 1 Cash.Proof.eps
   have q13 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Int.cast q11)) q13
   let q15 := Cash.Proof.pre m.rad 1 q5
   let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   have q18 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q16 q17)
   have q19 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q16 q17) q18
   have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q14 q19) (And.right (Cash.Rules.realCeil q3))
   let q21 := Cash.Proof.pre m.step 1 Cash.Proof.eps
   have q22 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 m.step) q22
   let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q25 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m.rad 1 Cash.Proof.eps)) q24
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 m.rad) q23 q25
   have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (room m)
   have q30 := fun (q28 : 0 < m.step⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (m.step⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q28
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q23 (@Cash.Proof.azl ℝ q4 q24)
   have q34 := fun (q31 : m.step ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q31
   have q35 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 m.step))
   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q38 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
   have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 m.step) q37 q38
   have q40 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (pos m)
   have q41 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.ge q24) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q36 q40 q41)
   have q44 := Or.resolve_right (Or.imp q30 q34 (And.left q35)) q43
   have q45 := Cash.Proof.preL m.step _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q45 rfl
   let q47 := Cash.Proof.pre m.step 1 q5
   let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   have q49 := Cash.Proof.mulL _ _ _ _ _ _ q46 q7 (@Cash.Proof.aj ℝ q4 q48 q16)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q47) (@Eq.refl Bool true)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q15) (@Eq.refl Bool true)
   have q52 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ q47) (Cash.Proof.leaf ⟨2, 0, 0⟩ q15)
   have q53 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q27 q44 q49) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q50 q51 q52)
   have q56 := fun (q54 : m.step = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q54
   have q58 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q48
   have q59 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
   have q61 := @Cash.Proof.normMul ℝ _ m.step (m.step⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (@Cash.Proof.normAtom ℝ q4 m.step) (@Cash.Proof.normAtom ℝ q4 (m.step⁻¹)) q60
   have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q61 q59) q58
   have q64 := fun (q57 : m.step * m.step⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q62 q57
   have q67 := fun (q65 : Cash.Proof.Holds Cash.Proof.Kind.eq q24) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q65 q40 q41)
   have q68 := Or.resolve_left (Or.imp q56 q64 (And.right (And.right q35))) q67
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q47) rfl
   have q71 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q47)
   have q72 := Cash.Proof.heqMul _ _ _ q68 (Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q71)
   have q73 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q53 q72 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q47 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q74 := Eq.trans (@Cash.Rules.castIntAdd ℝ q4 q11 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Int.cast q11)) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNum ℝ _ 1) (@Cash.Proof.normNat ℝ _ 1))
     (@Cash.Proof.ajs ℝ _ _ _))
   have q75 := Eq.trans (@Cash.Rules.castIntAdd ℝ q4 q11 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Int.cast q11)) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNum ℝ _ 1) (@Cash.Proof.normNat ℝ _ 1))
     (@Cash.Proof.ajs ℝ _ _ _))
   have q76 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q77 := Cash.Proof.both _ _ _ _ _ _ _ q76 q13 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q78 := Eq.trans (@Cash.Rules.castIntNeg ℝ q4 (n m)) (Cash.Proof.normNeg _ _ _ q75 q77)
   have q79 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q82 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q81 Cash.Proof.z Cash.Proof.z Cash.Proof.z q79 q80 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q83 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q84 := @Cash.Proof.aLeaf ℝ q4 q12 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q85 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q12)
   have q86 := Cash.Proof.normSub _ _ _ _ _ q74 (Cash.Proof.normNeg _ _ _ q78 q82) (Cash.Proof.both _ _ _ _ _ _ _ q83 q84 q85)
   have q87 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q15) (@Eq.refl Bool true)
   have q89 := @Cash.Proof.normMul ℝ _ 6 q3 (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q16 (Cash.Proof.leaf ⟨6, 0, 0⟩ q15) (@Cash.Proof.normNat ℝ q4 6) q9 q88
   have q90 := Cash.Proof.normSub (Int.cast (n m) - Int.cast (-n m)) _ _ _ _ q86 (Cash.Proof.normNeg _ _ _ q89 q87) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨1, 0, 1⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q4 q15) rfl
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q12) (@Eq.refl Bool true)
   let q95 := Cash.Proof.leaf ⟨0, 3, 0⟩ q15
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ q4 q95 q81)
   have q97 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q95 q81)
   have q99 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q100 := @Cash.Proof.aLeaf ℝ q4 q15 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
   let q101 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   have q102 := Cash.Proof.right0 _ _ _ _ _ q100 (@Cash.Proof.aj ℝ q4 q101 q81)
   have q103 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q101 q81)
   have q106 := fun (q1 : ¬Int.cast (n m) - Int.cast (-n m) ≤ 6 * q3) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q90 (Cash.Proof.negLE _ _ _ q1) :); have q98 := (Cash.Proof.hmul _ _ _ _ _ q91 (@Cash.Proof.hpos ℝ q4
     (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q92 q96 q97) :); have q104 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q73 q98 (Cash.Proof.both _ _ _ _ _ _ _ q99 q102 q103) :);
     have q105 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q104 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q76 (@Cash.Proof.both ℝ _ q16 q17 q101 q81 _ _ _ (@Cash.Proof.cLeaf ℝ _ q15 _ _ (@Eq.refl Bool true)) q80
     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q105 :)
   exact Classical.byContradiction q106)

def label (i : m.I) := m.tick i

def right (i : m.I) := m.label i + m.step

lemma bound (i : m.I) : |m.label i| ≤ 3*m.rad := by
  have h := Finset.mem_Ico.mp i.property
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   let q5 := Cash.Proof.pre m.step 1 Cash.Proof.eps
   let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 m.step) q4 (@Cash.Proof.azr ℝ q3 q6)
   have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (pos m)
   let q9 : ℝ := Int.cast (n m)
   let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNeg ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))) q11
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast i.val)) q12 (@Cash.Proof.ajs ℝ _ _ _)
   have q14 := @Cash.Proof.sendCmp ℝ q3 ℤ (Cash.embeddingInt ℝ) Cash.Proof.Kind.ge (-n m) i.val (And.left h)
   have q15 := Cash.Proof.preR q9 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q5)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   let q17 : ℝ := Cash.Proof.pre (Int.cast i.val) 1 Cash.Proof.eps
   have q18 := Cash.Proof.preL m.step _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q17)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 q5)
   let q21 := Cash.Proof.pre m.step 1 q17
   let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   have q23 := Cash.Proof.mulR _ _ _ _ _ _ q16 q19 (@Cash.Proof.ajs ℝ q3 q20 q22)
   have q24 := Cash.Proof.hmul _ _ _ _ _ q8 (Cash.Proof.certify _ _ _ _ q13 q14) q23
   let q25 := Int.cast i.val * m.step
   have q26 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre m.rad 1 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q26 rfl
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 3) (@Cash.Proof.normAtom ℝ q3 m.rad) q27
   have q29 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre m.rad 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|q25|)) (Cash.Proof.normNeg _ _ _ q28 q29) (@Cash.Proof.aj ℝ _ _ _)
   have q33 := Cash.Proof.preR m.step _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q17)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   have q35 := @Cash.Proof.normMul ℝ _ (Int.cast i.val) m.step (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q6 q22 (@Cash.Proof.normAtom ℝ q3 (Int.cast i.val)) (@Cash.Proof.normAtom ℝ q3 m.step) q34
   let q36 := Cash.Proof.pre |q25| 1 Cash.Proof.eps
   have q37 := @Cash.Proof.cLeaf ℝ q3 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|q25|)) q37
   let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
   have q40 := Cash.Proof.normSub _ _ _ _ _ q35 q38 (@Cash.Proof.ajs ℝ q3 q22 q39)
   have q42 := fun (q32 : |q25| = q25) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q40 q32
   have q44 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ q25 q22 q45 q35 q44) q38 (@Cash.Proof.ajs ℝ q3 q45 q39)
   have q48 := fun (q43 : |q25| = -q25) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q46 q43
   have q49 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 q25))
   have q51 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast i.val)) (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.ajs ℝ _ _ _)
   have q52 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := @Cash.Proof.cLeaf ℝ q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q55 := Cash.Proof.normNeg (Cash.Proof.node (Int.cast i.val) Cash.Proof.eps) _ _ q51 q54
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q57 := @Cash.Proof.ajs ℝ q3 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q58 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q56) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
   have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q9) q55 (Cash.Proof.right0 _ _ _ _ _ q57 q58)
   have q60 := @Cash.Proof.sendGap ℝ q3 ℤ (Cash.embeddingInt ℝ) i.val (n m) rfl (And.right h)
   have q61 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q59 q60) (@Cash.Proof.right0 ℝ _ _ _ _ q56 _ (@Cash.Proof.right0 ℝ _ _ q56 _ _ q56 q52 (@Cash.Proof.azl ℝ _ q56))
     (@Cash.Proof.aj ℝ _ q56 _))
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
   have q63 := @Cash.Proof.mulR ℝ _ q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q6 q20 q45 (Cash.Proof.node q45 q20) q16 q62 (@Cash.Proof.ajs ℝ q3 q20 q45)
   have q64 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q8 q61 q63
   have q66 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q5)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
   have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q9) (@Cash.Proof.normAtom ℝ q3 m.step) q67
   have q69 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q9 1 q5) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := Cash.Proof.normSub _ _ _ _ _ q28 (Cash.Proof.normNeg _ _ _ q68 q69) (@Cash.Proof.ajs ℝ _ _ _)
   have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q70 (@And.right _ _ (@And.right _ _ (@edges m)))
   have q79 := fun (q1 : ¬|label m i| ≤ 3 * m.rad) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (Cash.Proof.negLE _ _ _ q1) :); have q65 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q64
     (@Cash.Proof.both ℝ _ _ _ q45 q20 _ _ _ (@Cash.Proof.aj ℝ _ _ q45) (@Cash.Proof.ajs ℝ _ _ q20) (@Cash.Proof.aj ℝ _ _ _)) :); have q72 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q65 q71 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@Cash.Proof.both ℝ _ q20 _ _ _ _ _ _ q69 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) :); have q74 := (fun (q50 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q39 q22)) =>
     have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q50 q72 (@Cash.Proof.both ℝ _ q39 q22 _ q45 _ _ _ (@Cash.Proof.cLeaf ℝ _ q36 _ _ rfl) q44 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q73 :) :);
     have q75 := (Or.resolve_left (Or.imp q42 q48 (And.right q49)) q74 :); have q76 := (Cash.Proof.hadd _ _ _ _ _ q31 q75 (@Cash.Proof.left0 ℝ _ _ _ _ q45 _ (@Cash.Proof.right0 ℝ _ q39 q45 _ _ q45 q37 (@Cash.Proof.azl ℝ _ q45))
     (@Cash.Proof.aj ℝ _ q45 _)) :); have q77 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q76 q71 (@Cash.Proof.left1 ℝ _ q45 _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
     (@Cash.Proof.aj ℝ _ q45 _)) :); have q78 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q24 q77 (@Cash.Proof.both ℝ _ q22 q20 q45 _ _ _ _ q44 q69 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q78 :)
   exact Classical.byContradiction q79)

lemma order (i : m.I) : m.label i ≤ m.right i := by (set_option backward.isDefEq.respectTransparency false in
                                                     have q5 := fun (q1 : ¬label m i ≤ right m i) => have q2 : (0 : ℝ) < m.step := ((pos m) :); have q3 : ((label m i + m.step) : ℝ) < (label m i) := ((not_le.mp q1) :);
                                                       (lt_irrefl _ (by linear_combination q2 + q3 : (0 : ℝ) < 0) :)
                                                     exact Classical.byContradiction q5)

lemma near {R : Stage K} {x y : R.A} {l : Line} {i : m.I}
    (h : R.Matches (R.box l (m.label i) (m.right i)) x y) :
    R.Near l m.step (m.label i) y :=
  ⟨(h.low (m.order i)).lower (by (set_option backward.isDefEq.respectTransparency false in
                                  have q5 := fun (q1 : ¬label m i - m.step ≤ label m i) => have q2 : (0 : ℝ) < m.step := ((pos m) :); have q3 : ((label m i) : ℝ) < (label m i - m.step) := ((not_le.mp q1) :);
                                    (lt_irrefl _ (by linear_combination q2 + q3 : (0 : ℝ) < 0) :)
                                  exact Classical.byContradiction q5)),h.upper (m.order i)⟩

end Mesh

namespace Game

variable (G : Game K) [G.Live] {g : ℝ} {x : G.Signal}

/-- Bin slopes on an interval. -/
lemma mesh (m : Mesh) (hg : 1 ≤ g) (cnt : Fintype.card m.I ≤ exp g)
    (hx : Integer g x) (l : Line) :
    G.Get g (fun U => ∃ f : m.I → G.Signal, (∑ i, f i) = x ∧
      (∀ i, Integer (65*g) (f i)) ∧
      ∀ w ∈ U, w.R.Bounded l m.rad (w.e x) →
        ∀ i, w.Box l (m.label i) (m.right i) x (f i)) := by
  rw [m.size] at cnt
  refine (G.bin hg hx l _ m.tick_mono _ _ m.length cnt).map ?_

  rintro U ⟨f,e,_,sm,h⟩
  refine ⟨fun i => f i, (Finset.sum_attach _ f).trans e, fun i => sm i, ?_⟩
  intro w hw hb i
  simpa only [m.tick_add,Mesh.right,Mesh.label] using
    h w hw _ (-m.rad) m.edges.1 (by rw [neg_neg]; exact m.edges.2.1) hb.lo hb.hi i

end Game

namespace Mesh

lemma cover (m : Mesh) {R : Stage K} {r : ℝ} (hr : 0 < r)
    {x : R.A} (hx : R.Rate r x) {l : Line}
    (lo : R.Mark l (-m.rad*r) x) (hi : R.Mark (-l) (-m.rad*r) x) :
    ∑ i, R.box l (m.label i) (m.right i) x = x := by
  simp only [box_def,right,label, ← tick_add]
  refine (Finset.sum_attach _ (fun i => R.high l (m.tick i) x - R.high l (m.tick (i+1)) x)).trans ?_
  rw [Game.telescope (fun i => R.high l (m.tick i) x) m.length.le,
      hx.high_eq lo (by (set_option backward.isDefEq.respectTransparency false in
                         have q5 := fun (q1 : ¬tick m (-n m) * r < -m.rad * r) => have q2 : ((-m.rad * r) : ℝ) ≤ (tick m (-n m) * r) := ((not_lt.mp q1) :); have q3 : ((tick m (-n m)) : ℝ) < (-m.rad) := ((And.left (edges m)) :);
                           (lt_irrefl _ (by linear_combination q2 + (mul_pos (sub_pos.mpr q3) (sub_pos.mpr hr)) : (0 : ℝ) < 0) :)
                         exact Classical.byContradiction q5)),
      hx.high_zero hi (by (set_option backward.isDefEq.respectTransparency false in
                           have q5 := fun (q1 : ¬-(-m.rad * r) < tick m (n m) * r) => have q2 : (m.rad : ℝ) < (tick m (n m)) := ((And.left (@And.right _ _ (@edges m))) :);
                             have q3 : ((tick m (n m) * r) : ℝ) ≤ (-(-m.rad * r)) := ((not_lt.mp q1) :); (lt_irrefl _ (by linear_combination (mul_pos (sub_pos.mpr hr) (sub_pos.mpr q2)) + q3 : (0 : ℝ) < 0) :)
                           exact Classical.byContradiction q5)),sub_zero]

end Mesh
end OAI.NumberTheory.RankCircuits.Sharp
