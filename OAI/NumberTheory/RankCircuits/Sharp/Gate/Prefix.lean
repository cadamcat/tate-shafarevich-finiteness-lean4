-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Crown

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real Stage

variable {K : Type} [Field K] {R : Stage K}

namespace Crown

variable {L : ℕ}

/-- Prefix encoder assurances, at one test. -/
structure Prefix (m : ℕ) (g : ℝ) (ϖ : K) (tint : Fin L → K)
    (x p : Fin L → R.A) (y : R.A) : Prop where
  track (T : R.Track) (o : R.Point) :
    (∀ i, T.Window 1 (log o.r - log L) (exp (-4*g)) (x i)) →
    (∀ i, T.On 0 (p i)) →
    T.port m o.r (o.e y)
  specialize (h : R.Hue) (cmp : ∀ i, h.Like (x i) (tint i • p i)) :
    ∃ u : Fin L → R.A, (∀ i, Pure L (p i) (u i)) ∧ h.Like y (∑ i, ϖ^i.val • u i)

namespace Prefix

variable {m : ℕ} {g : ℝ} {ϖ : K} {tint : Fin L → K}

lemma of_rows (hm : m ≤ L) {η : ℝ} (e : 4*η*L ≤ exp (-4*g)) {coeff : Fin L → K}
    (factor : ∀ i, coeff i * tint i ^ m = ϖ ^ i.val)
    {x p : Fin L → R.A} {u : Fin L → ℕ → R.A}
    (hu : ∀ i, Row L η (x i) (p i) (u i)) :
    Prefix m g ϖ tint x p (∑ i, coeff i • u i m) where
  track T o hx hp := by
    simp only [map_sum,map_smul]
    refine Port.sum _ (fun i _ => T.scalar _ _ ?_ _)
    exact (hu i).track T _ _ (hx i) (hp i) m hm o (by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 _
                                                       let q2 := log o.r - (log o.r - log (Nat.cast L) + log (Nat.cast L))
                                                       let q3 := |q2|
                                                       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                       let q5 := rexp (-4 * g)
                                                       let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                       let q8 := |q2|
                                                       let q9 := Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps
                                                       have q10 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log (Nat.cast L))) q10
                                                       let q12 := Cash.Proof.pre (log o.r) 1 Cash.Proof.eps
                                                       have q13 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                       have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (log o.r)) q11 q13
                                                       have q15 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q16 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                                                       have q17 := Cash.Proof.normAdd _ _ _ _ _ q14 (@Cash.Proof.normAtom ℝ q7 (log (Nat.cast L))) (Cash.Proof.left1 _ _ _ _ _ q15 q16)
                                                       have q18 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (log o.r)) (Cash.Proof.normNeg _ _ _ q17 q18) q18
                                                       let q20 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                       have q21 := @Cash.Proof.cLeaf ℝ q7 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q21
                                                       let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                                                       have q24 := Cash.Proof.normSub _ _ _ _ _ q19 q22 (@Cash.Proof.azl ℝ q7 q23)
                                                       have q26 := fun (q6 : q8 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q24 q6
                                                       have q29 := fun (q27 : q8 = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ q23 q23 (@Cash.Proof.normNeg ℝ _ q2 _ _ q19 (@Cash.Proof.azl ℝ _ _)) q22
                                                         (@Cash.Proof.azl ℝ q7 q23)) q27
                                                       have q30 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q2))
                                                       have q32 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre η 1 Cash.Proof.eps)
                                                       have q33 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q32 rfl
                                                       have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) (@Cash.Proof.normAtom ℝ q7 η) q33
                                                       have q35 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)
                                                       have q36 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL η _ _ _ 1 q35) rfl
                                                       have q37 := Cash.Proof.normMul _ _ _ _ _ q34 (@Cash.Proof.normAtom ℝ q7 (Nat.cast L)) q36
                                                       have q38 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre η 1 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                       have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (Cash.Proof.normNeg _ _ _ q37 q38) (@Cash.Proof.ajs ℝ _ _ _)
                                                       have q40 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre η 1 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                       have q41 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q5 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                       have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (Cash.Proof.normNeg _ _ _ q39 q42) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                         (@Cash.Proof.aj ℝ _ _ _))
                                                       have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 e
                                                       have q46 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q5 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q47 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
                                                       have q48 := Cash.Proof.both _ _ _ _ _ _ _ q38 (Cash.Proof.left0 _ _ _ _ _ q46 q47) q47
                                                       have q49 := @Cash.Proof.cLeaf ℝ q7 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q54 := fun (q1 : ¬q3 ≤ q5 - 4 * η * Nat.cast L) => have q44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 (@Cash.Proof.negLE ℝ _ q3 _ q1) :); have q51 := (fun
                                                         (q31 : Cash.Proof.Holds Cash.Proof.Kind.eq q23) => have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 (Cash.Proof.hadd _ _ _ _ _ q44 q45 q48) q49 :);
                                                         (Cash.Proof.hfalse q50 :) :); have q52 := (Or.resolve_left (Or.imp q26 q29 (And.right q30)) q51 :); have q53 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q52
                                                         (Cash.Proof.hadd _ _ _ _ _ q44 q45 q48) q49 :); (Cash.Proof.hfalse q53 :)
                                                       exact Classical.byContradiction q54))
  specialize h cmp := by
    refine ⟨fun i => u i 0,fun i => (hu i).pure,Hue.Like.sum ?_⟩
    intro i _
    simpa only [smul_smul,factor] using
      ((hu i).specialize h _ (cmp i) m hm).smul (coeff i)

variable {x p : Fin L → R.A} {y : R.A}

lemma quiet (c : Prefix m g ϖ tint x p y) (h : R.Hue) (cmp : ∀ i, h.Like (x i) (tint i • p i))
    (hp : ∀ i, h.ink.On (p i)) : h.ink.On y := by
  obtain ⟨u,pu,e⟩ := c.specialize h cmp
  exact e.ink (Port.On.sum (fun i _ =>
    ((pu i).quiet h (hp i)).smul h.ideal.scalar _))

end Prefix
end Crown

namespace Stage.Layers

variable {B : R.Layers} {ϖ : K} {h : R.Hue}

/-- Test at 2; additional layer laws in presence of noise ideal. -/
structure Decode (B : R.Layers) (h : R.Hue) (ϖ : K) : Prop where
  quiet {x : R.A} : B.port 0 x → h.ink x → ∀ n, B.port n x
  step n x : B.port 0 x → (B.port (n+1) (ϖ • x) ↔ B.port n x)

namespace Decode

variable {x y : R.A} {n : ℕ}

lemma transfer (d : B.Decode h ϖ) (hx : B.Level n x) (hy : B.Level 0 y)
    (e : h.Like y x) : B.Level n y := by
  have := hy.sub (hx.lower (Nat.zero_le _))
  have hh : B.Level n (y-x) := fun p => d.quiet (this p) (e p) n
  simpa only [sub_add_cancel] using hh.add hx

lemma raise (d : B.Decode h ϖ) (hx : B.Level n x) :
    B.Level (n+1) (ϖ • x) := by
  intro o; rw [map_smul]
  exact (d.step n _ (hx.lower (Nat.zero_le _) o)).mpr (hx o)

lemma power (d : B.Decode h ϖ) (k : ℕ) (hx : B.Level n x) :
    B.Level (n+k) (ϖ^k • x) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ',mul_smul]; exact d.raise ih

lemma unpower (d : B.Decode h ϖ) (hx : B.Level 0 x) (k : ℕ)
    (g : B.Level (n+k) (ϖ^k • x)) : B.Level n x := by
  induction k with
  | zero => simpa using g
  | succ k ih =>
    rw [pow_succ',mul_smul] at g
    have f := (d.power k hx).lower (Nat.zero_le _)
    apply ih; intro o
    exact (d.step _ _ (f o)).mp (by rw [← map_smul]; exact g o)

open Crown

variable {L : ℕ} {u p : Fin L → R.A}


lemma recover (d : B.Decode h ϖ) (pure : ∀ i, Pure L (p i) (u i))
    (bits : ∀ i, B.Level 0 (p i))
    (paid : B.Level (L*n) (∑ i, ϖ^i.val • u i)) : ∀ i, B.Level n (p i) := by
  induction n with
  | zero => exact bits
  | succ n ih =>
    have prev := ih (paid.lower (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := L * (n + 1)
                                     let q3 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                                     have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℚ q3) (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                     have q5 := @Cash.Proof.azr ℚ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps))
                                     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast L)) q4 q5
                                     have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℚ q3 L)
                                     have q8 := @Cash.Proof.epsL ℚ q3 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q8) rfl
                                     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast L)) (@Cash.Proof.normAtom ℚ q3 (Nat.cast n)) q9
                                     have q11 := Eq.trans (@Cash.Rules.castNatAdd ℚ q3 n 1) (@Cash.Proof.normAdd ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast n)) (@Cash.Proof.normNat ℚ _ 1) (@Cash.Proof.ajs ℚ _ _ _))
                                     have q12 := @Cash.Proof.epsR ℚ q3 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)
                                     have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                     have q14 := Cash.Proof.mulR _ _ _ _ _ _ q13 q9 (@Cash.Proof.ajs ℚ _ _ _)
                                     have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast L)) q11 q14
                                     have q16 := Eq.trans (@Cash.Rules.castNatMul ℚ q3 L (n + 1)) q15
                                     have q17 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ q16 (@Cash.Proof.normOne ℚ q3) (@Cash.Proof.ajs ℚ _ _ _)
                                     have q18 := @Cash.Proof.cLeaf ℚ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q19 := @Cash.Proof.cLeaf ℚ q3 (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q20 := @Cash.Proof.cLeaf ℚ q3 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                     have q22 := Cash.Proof.both _ _ _ _ _ _ _ q18 q21 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                     have q23 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast q2) Cash.Proof.eps) _ _ q17 q22
                                     have q24 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℚ q3 L n) q10) q23 (@Cash.Proof.right1 ℚ _ _ _ _ _ _ (@Cash.Proof.right0 ℚ _ _ _ _ _ _ q19 (@Cash.Proof.azl ℚ _ _))
                                       (@Cash.Proof.aj ℚ _ _ _))
                                     have q26 := @Cash.Proof.azl ℚ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps))
                                     have q29 := fun (q1 : ¬L * n ≤ q2) => have q25 := (@Cash.Proof.sendGap ℚ q3 ℕ (Cash.embeddingNat ℚ) q2 (L * n) rfl (Cash.Proof.negLE _ _ _ q1) :); have q27 := (Cash.Proof.hadd _ _ _ _ _
                                       (@Cash.Proof.hpos ℚ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q24 q25) (Cash.Proof.right0 _ _ _ _ _ q18 q26) :); have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q27 q20 :);
                                       (Cash.Proof.hfalse q28 :)
                                     exact Classical.byContradiction q29)))
    intro i
    induction i using WellFoundedLT.induction with
    | ind i rec =>
      have hp j := (pure j).level B n (prev j)
      have paid' := paid.lower (show L*n+1+i.val ≤ L*(n+1) by (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                                                               have q3 := @Cash.Proof.epsL ℚ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                                               have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q3) rfl
                                                               have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast L)) (@Cash.Proof.normAtom ℚ q2 (Nat.cast n)) q4
                                                               have q6 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℚ q2 L n) q5) (@Cash.Proof.normNat ℚ q2 1) (@Cash.Proof.ajs ℚ _ _ _)
                                                               have q7 := Eq.trans (@Cash.Rules.castNatAdd ℚ q2 (L * n) 1) q6
                                                               have q8 := Cash.Proof.normAdd _ _ _ _ _ q7 (@Cash.Proof.normAtom ℚ q2 (Nat.cast i.val)) (@Cash.Proof.left0 ℚ _ _ _ _ _ _ (@Cash.Proof.aj ℚ _ _ _) (@Cash.Proof.aj ℚ _ _ _))
                                                               have q9 := Eq.trans (@Cash.Rules.castNatAdd ℚ q2 (L * n + 1) i.val) q8
                                                               have q10 := Eq.trans (@Cash.Rules.castNatAdd ℚ q2 n 1) (@Cash.Proof.normAdd ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast n)) (@Cash.Proof.normNat ℚ q2 1)
                                                                 (@Cash.Proof.ajs ℚ _ _ _))
                                                               have q11 := @Cash.Proof.epsR ℚ q2 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)
                                                               have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                                               have q13 := Cash.Proof.mulR _ _ _ _ _ _ q12 q4 (@Cash.Proof.ajs ℚ _ _ _)
                                                               have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast L)) q10 q13
                                                               have q15 := Eq.trans (@Cash.Rules.castNatMul ℚ q2 L (n + 1)) q14
                                                               have q16 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ q15 (@Cash.Proof.normOne ℚ q2) (@Cash.Proof.ajs ℚ _ _ _)
                                                               have q17 := @Cash.Proof.cLeaf ℚ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q18 := @Cash.Proof.cLeaf ℚ q2 (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q19 := @Cash.Proof.cLeaf ℚ q2 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                                               have q21 := Cash.Proof.both _ _ _ _ _ _ _ q17 q20 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                                               have q22 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast (L * (n + 1))) Cash.Proof.eps) _ _ q16 q21
                                                               have q23 := Cash.Proof.normSub _ _ _ _ _ q9 q22 (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℚ _ _ _ _ _ _ q17 (@Cash.Proof.azl ℚ _ _))
                                                                 (@Cash.Proof.right0 ℚ _ _ _ _ _ _ q18 (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.aj ℚ _ _ _))
                                                               have q25 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast i.val)) (@Cash.Proof.normOne ℚ q2) (@Cash.Proof.ajs ℚ _ _ _)
                                                               have q26 := @Cash.Proof.cLeaf ℚ q2 (Cash.Proof.pre (Nat.cast i.val) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q27 := Cash.Proof.both _ _ _ _ _ _ _ q17 q26 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                                               have q28 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast i.val) Cash.Proof.eps) _ _ q25 q27
                                                               have q29 := @Cash.Proof.ajs ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast i.val) 1 Cash.Proof.eps)))
                                                               have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast L)) q28 q29
                                                               have q31 := @Cash.Proof.sendGap ℚ q2 ℕ (Cash.embeddingNat ℚ) i.val L rfl (And.right (@Cash.Rules.fin_bound ℚ q2 L i))
                                                               have q32 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℚ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q30 q31) (@Cash.Proof.right0 ℚ _ _ _ _ _ _
                                                                 (@Cash.Proof.right0 ℚ _ _ _ _ _ _ q17 (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.aj ℚ _ _ _))
                                                               have q34 := fun (q1 : ¬L * n + 1 + i.val ≤ L * (n + 1)) => have q24 := (Cash.Proof.certify _ _ _ _ q23 (@Cash.Proof.sendGap ℚ _ ℕ _ _ _ rfl (@Cash.Proof.negLE ℕ _ _ _ q1)) :);
                                                                 have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q32 (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _ q26 (@Cash.Proof.cLeaf ℚ _ _ _ _ rfl)
                                                                 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q33 :)
                                                               exact Classical.byContradiction q34))
      have other : B.Level (L*n+1+i.val)
          (∑ j ∈ Finset.univ.erase i, ϖ^j.val • u j) := by
        apply Level.sum
        intro j hj
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with e|e
        · exact (d.power j.val ((pure j).level B _ (rec j e))).lower (by (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 := L * (n + 1)
                                                                          let q3 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                                                                          have q4 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ _ _) (@Cash.Proof.normNeg ℚ _ _ _ _
                                                                            (@Cash.Proof.normZero ℚ _) (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.azr ℚ _ _)) (And.left (@Cash.Rules.fin_bound ℚ q3 L j))
                                                                          have q5 := @Cash.Proof.epsL ℚ q3 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                                                          have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q5) rfl
                                                                          have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast L)) (@Cash.Proof.normAtom ℚ q3 (Nat.cast n)) q6
                                                                          have q8 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℚ q3 L n) q7) (@Cash.Proof.normNat ℚ q3 1) (@Cash.Proof.ajs ℚ _ _ _)
                                                                          have q9 := Eq.trans (@Cash.Rules.castNatAdd ℚ q3 (L * n) 1) q8
                                                                          have q10 := Cash.Proof.normAdd _ _ _ _ _ q9 (@Cash.Proof.normAtom ℚ q3 (Nat.cast i.val)) (@Cash.Proof.left1 ℚ _ _ _ _ _ _ (@Cash.Proof.aj ℚ _ _ _)
                                                                            (@Cash.Proof.aj ℚ _ _ _))
                                                                          have q11 := Eq.trans (@Cash.Rules.castNatAdd ℚ q3 (L * n + 1) i.val) q10
                                                                          have q12 := Eq.trans (@Cash.Rules.castNatAdd ℚ q3 n 1) (@Cash.Proof.normAdd ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast n)) (@Cash.Proof.normNat ℚ q3 1)
                                                                            (@Cash.Proof.ajs ℚ _ _ _))
                                                                          let q13 : ℚ := Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps
                                                                          have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℚ q3 q13) rfl
                                                                          have q15 := Cash.Proof.mulR _ _ _ _ _ _ q14 q6 (@Cash.Proof.ajs ℚ _ _ _)
                                                                          have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast L)) q12 q15
                                                                          have q17 := Eq.trans (@Cash.Rules.castNatMul ℚ q3 L (n + 1)) q16
                                                                          have q18 := Cash.Proof.normAdd _ _ _ _ _ q17 (@Cash.Proof.normAtom ℚ q3 (Nat.cast j.val)) (@Cash.Proof.ajs ℚ _ _ _)
                                                                          have q19 := Eq.trans (@Cash.Rules.castNatAdd ℚ q3 q2 j.val) q18
                                                                          have q20 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ q19 (@Cash.Proof.normOne ℚ q3) (@Cash.Proof.left0 ℚ _ _ _ _ _ _ (@Cash.Proof.ajs ℚ _ _ _)
                                                                            (@Cash.Proof.aj ℚ _ _ _))
                                                                          have q21 := @Cash.Proof.cLeaf ℚ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q22 := @Cash.Proof.cLeaf ℚ q3 (Cash.Proof.pre (Nat.cast j.val) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                          have q24 := @Cash.Proof.cLeaf ℚ q3 (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q25 := @Cash.Proof.cLeaf ℚ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                          have q27 := Cash.Proof.both _ _ _ _ _ _ _ q23 q26 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                          have q28 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast (q2 + j.val)) Cash.Proof.eps) _ _ q20 q27
                                                                          have q29 := Cash.Proof.normSub _ _ _ _ _ q11 q28 (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℚ _ _ _ _ _ _ q21 (@Cash.Proof.azl ℚ _ _))
                                                                            (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _ q24 (@Cash.Proof.ajs ℚ _ _ _) (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.aj ℚ _ _ _))
                                                                          have q32 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast i.val)) (@Cash.Proof.normOne ℚ q3) (@Cash.Proof.ajs ℚ _ _ _)
                                                                          let q33 : ℚ := Cash.Proof.pre (Nat.cast i.val) 1 Cash.Proof.eps
                                                                          have q34 := @Cash.Proof.cLeaf ℚ q3 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q35 := Cash.Proof.both _ _ _ _ _ _ _ q21 q34 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                          have q36 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast i.val) Cash.Proof.eps) _ _ q32 q35
                                                                          have q37 := @Cash.Proof.aj ℚ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
                                                                          have q38 := @Cash.Proof.aj ℚ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33))
                                                                          have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast L)) q36 (Cash.Proof.right1 _ _ _ _ _ q37 q38)
                                                                          have q40 := @Cash.Proof.sendGap ℚ q3 ℕ (Cash.embeddingNat ℚ) i.val L rfl (And.right (@Cash.Rules.fin_bound ℚ q3 L i))
                                                                          have q43 := fun (q1 : ¬L * n + 1 + i.val ≤ q2 + j.val) => have q30 := (Cash.Proof.certify _ _ _ _ q29 (@Cash.Proof.sendGap ℚ _ ℕ _ _ _ rfl
                                                                            (@Cash.Proof.negLE ℕ _ _ _ q1)) :); have q31 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℚ q3 (⟨1, 0, 0⟩) rfl) q30 (@Cash.Proof.right0 ℚ _ _ _ _ _ _
                                                                            (@Cash.Proof.aj ℚ _ _ _) (@Cash.Proof.aj ℚ _ _ _)) :); have q41 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q31 (Cash.Proof.certify _ _ _ _ q39 q40)
                                                                            (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℚ _ _ _ _ _ _ q21 (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _
                                                                            (@Cash.Proof.cLeaf ℚ _ q13 _ _ rfl) q34 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)) (@Cash.Proof.azr ℚ _ _)) :);
                                                                            have q42 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q41 q22 :); (Cash.Proof.hfalse q42 :)
                                                                          exact Classical.byContradiction q43))
        · exact (d.power j.val (hp j)).lower (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := L * n
                                                  let q3 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                                                  have q4 := @Cash.Proof.epsL ℚ q3 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                                  have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q4) rfl
                                                  have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast L)) (@Cash.Proof.normAtom ℚ q3 (Nat.cast n)) q5
                                                  have q7 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℚ q3 L n) q6) (@Cash.Proof.normNat ℚ q3 1) (@Cash.Proof.ajs ℚ _ _ _)
                                                  have q8 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatAdd ℚ q3 q2 1) q7) (@Cash.Proof.normAtom ℚ q3 (Nat.cast i.val)) (@Cash.Proof.left1 ℚ _ _ _ _ _ _
                                                    (@Cash.Proof.aj ℚ _ _ _) (@Cash.Proof.aj ℚ _ _ _))
                                                  have q9 := Eq.trans (@Cash.Rules.castNatAdd ℚ q3 (q2 + 1) i.val) q8
                                                  have q10 := Eq.trans (@Cash.Rules.castNatAdd ℚ q3 q2 j.val) (@Cash.Proof.normAdd ℚ _ _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℚ q3 L n) q6) (@Cash.Proof.normAtom ℚ _ _)
                                                    (@Cash.Proof.ajs ℚ _ _ _))
                                                  let q11 : ℚ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast j.val) 1 Cash.Proof.eps)
                                                  have q12 := @Cash.Proof.ajs ℚ q3 q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                  have q13 := @Cash.Proof.aj ℚ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre
                                                    (Nat.cast n) 1 Cash.Proof.eps)))
                                                  have q14 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ q10 (@Cash.Proof.normOne ℚ q3) (Cash.Proof.left0 _ _ _ _ _ q12 q13)
                                                  have q15 := @Cash.Proof.cLeaf ℚ q3 (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q16 := @Cash.Proof.cLeaf ℚ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q17 := @Cash.Proof.cLeaf ℚ q3 (Cash.Proof.pre (Nat.cast j.val) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                  have q19 := Cash.Proof.both _ _ _ _ _ _ _ q18 q15 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                  have q20 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast (q2 + j.val)) Cash.Proof.eps) _ _ q14 q19
                                                  have q21 := Cash.Proof.normSub _ _ _ _ _ q9 q20 (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℚ _ _ _ _ _ _ q16 (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.left0 ℚ _ _ _ _ _ _ q15
                                                    (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.aj ℚ _ _ _))
                                                  have q23 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast i.val)) (@Cash.Proof.normOne ℚ q3) (@Cash.Proof.ajs ℚ _ _ _)
                                                  have q24 := @Cash.Proof.cLeaf ℚ q3 (Cash.Proof.pre (Nat.cast i.val) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q25 := Cash.Proof.both _ _ _ _ _ _ _ q16 q24 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                  have q26 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast i.val) Cash.Proof.eps) _ _ q23 q25
                                                  have q27 := @Cash.Proof.ajs ℚ q3 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                  have q28 := @Cash.Proof.aj ℚ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast i.val) 1 Cash.Proof.eps))
                                                  have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast j.val)) q26 (Cash.Proof.right0 _ _ _ _ _ q27 q28)
                                                  have q30 := @Cash.Proof.sendGap ℚ q3 (Fin L) (Cash.Rules.instEmbeddingFinOfIsStrictOrderedRing ℚ) i j rfl e
                                                  have q31 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℚ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q29 q30) (@Cash.Proof.right0 ℚ _ _ _ _ q11 _
                                                    (@Cash.Proof.right0 ℚ _ _ q11 _ _ q11 q16 (@Cash.Proof.azl ℚ _ q11)) (@Cash.Proof.aj ℚ _ q11 _))
                                                  have q33 := fun (q1 : ¬q2 + 1 + i.val ≤ q2 + j.val) => have q22 := (Cash.Proof.certify _ _ _ _ q21 (@Cash.Proof.sendGap ℚ _ ℕ _ _ _ rfl (@Cash.Proof.negLE ℕ _ _ _ q1)) :);
                                                    have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q31 (@Cash.Proof.both ℚ _ _ _ q11 _ _ _ _ (@Cash.Proof.cLeaf ℚ _ _ _ _ rfl) q24 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)) :);
                                                    (Cash.Proof.hfalse q32 :)
                                                  exact Classical.byContradiction q33))
      apply (pure i).next B n (prev i)
      refine d.unpower ((hp i).lower (Nat.zero_le _)) i.val ?_
      have c := paid'.sub other
      rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right] at c

end Decode
end Stage.Layers

namespace Crown

variable {m L : ℕ} {g : ℝ} {ϖ : K} {tint : Fin L → K}

lemma Prefix.decode {x p : Fin L → R.A} {y b : R.A} (c : Prefix m g ϖ tint x p y)
    {B : R.Layers} {h : R.Hue} (d : B.Decode h ϖ)
    (cmp : ∀ i, h.Like (x i) (tint i • p i))
    (bits : ∀ i, B.Level 0 (p i))
    (e : h.Like y b) {n : ℕ} (hb : B.Level (L*n) b) :
    ∀ i, B.Level n (p i) := by
  obtain ⟨u,pu,t⟩ := c.specialize h cmp
  apply d.recover pu bits
  exact d.transfer hb (Layers.Level.sum (fun i _ =>
    (d.power i.val ((pu i).level B _ (bits i))).lower (Nat.zero_le _))) (t.symm.trans e)

open Encoder Game

def budget (C W : ℝ) := 16*C + W + 1

set_option maxHeartbeats 4000000 in
/-- Realization. Writing in wide mode for simplicity. -/
theorem code (G : Game K) [G.Live] {C w W : ℝ} (fuel : Fuel (.wide (K := K)) C)
    (hg : 32 ≤ g) (hm : m ≤ L) (dyadic : ∃ k : ℕ, L = 2^k)
    (hW : 0 ≤ W)
    (factor : ∀ i : Fin L, ∃ c, c * tint i ^ m = ϖ ^ i.val ∧
      Zoom.Bound .wide (L*W) c)
    {x p : Fin L → G.Signal} (hx : ∀ i, Width .wide w (x i)) (hp : ∀ i, Width .wide w (p i)) :
    G.Get (g+1) (fun U => ∃ y,
      Width .wide (L*w + budget C W * L * (g+log L)) y ∧
      ∀ v ∈ U, Prefix m g ϖ tint (fun i => v.e (x i)) (fun i => v.e (p i)) (v.e y)) := by
  choose c f hc using factor
  have hl : 1 ≤ L := by obtain ⟨k,rfl⟩ := dyadic; exact Nat.one_le_pow _ _ (by decide)
  have log := log_nonneg (show 1 ≤ (L:ℝ) by exact_mod_cast hl)
  let t := 8*(g+Real.log L)
  have ht : 32 ≤ t := by unfold t; (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                    let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    have q5 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                      (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) log
                                    have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨28, 0, 0⟩) (⟨28, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q7 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨28, 0, 0⟩) rfl) q6
                                    have q8 := @Cash.Proof.normAtom ℝ q4 (Real.log (Nat.cast L))
                                    have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 g) q8 (@Cash.Proof.ajs ℝ _ _ _)
                                    let q10 := Cash.Proof.pre (Real.log (Nat.cast L)) 1 Cash.Proof.eps
                                    have q11 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q10) rfl
                                    let q12 := Cash.Proof.pre g 1 Cash.Proof.eps
                                    have q13 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q12) rfl
                                    have q14 := Cash.Proof.mulR _ _ _ _ _ _ q11 q13 (@Cash.Proof.aj ℝ _ _ _)
                                    have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 8) q9 q14
                                    have q16 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                    have q17 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                    have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                    have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 32) (Cash.Proof.normNeg _ _ _ q15 q18) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                    have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q12) rfl
                                    have q22 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 7⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
                                    have q24 := Cash.Proof.mulL _ _ _ _ _ _ q22 q23 (@Cash.Proof.aj ℝ _ _ _)
                                    let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                    have q26 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                    have q28 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨28, 0, 0⟩) (⟨4, 0, 0⟩) (⟨32, 0, 0⟩) rfl
                                    have q29 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) q25
                                    have q30 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q25 (Cash.Proof.leaf ⟨28, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                                      ⟨32, 0, 0⟩ Cash.Proof.eps) q25) q28 q29
                                    have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                    have q33 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                    have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q33
                                    have q35 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                    have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 g) q34 q35
                                    have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 hg
                                    have q39 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q41 := fun (q1 : ¬32 ≤ 8 * (g + Real.log (Nat.cast L))) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (Cash.Proof.negLE _ _ _ q1) :); have q27 := (Cash.Proof.hmul _ _ _ _ _ q20
                                      (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 7⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q24 q21 q26) :); have q32 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q7 q27
                                      (Cash.Proof.right0 _ _ _ _ _ q30 q31) :); have q38 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q32 q37 (@Cash.Proof.both ℝ _ _ _ _ _ q25 _ q25 (@Cash.Proof.left0 ℝ _ _ q25 _ _ q25 q33
                                      (@Cash.Proof.azl ℝ _ q25)) (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.azr ℝ _ q25)) :); have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q5 q38 q39 :); (Cash.Proof.hfalse q40 :)
                                    exact Classical.byContradiction q41)
  refine Win.weaken ((Win.batch (fun i =>
    make G fuel (hx i) (hp i) ht L dyadic)).map ?_) ?_
  · intro U h
    choose u hu row using h
    refine ⟨∑ i, c i • u i m, Width.sum (fun i _ => (hu i m hm).smul (hc i)) ?_,
      fun v hv => ?_⟩
    · rw [Finset.card_univ,Fintype.card_fin, ← log_le_iff_le_exp (by positivity)]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _
       let q2 := Real.log (Nat.cast L)
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q6 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps))
       have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast L)) q5 q6
       have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (@Cash.Rules.natNonneg ℝ q4 L)
       have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       let q10 := Cash.Proof.pre W 1 Cash.Proof.eps
       have q11 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
       have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 W) q9 q11
       have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 hW
       have q14 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q10)
       have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
       have q16 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
       have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q16
       let q18 := Cash.Proof.pre g 1 Cash.Proof.eps
       have q19 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
       have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 g) q17 q19
       have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 hg
       have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
       have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR ℝ q4 q18) rfl
       have q24 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q18)
       have q25 := Cash.Proof.hmul _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q24)
       let q26 := Cash.Proof.pre (Nat.cast L) 1 q10
       have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) rfl
       have q28 := Cash.Proof.preL W _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q18)
       have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q28) rfl
       have q30 := Cash.Proof.mulR _ _ _ _ _ _ q27 q29 (@Cash.Proof.aj ℝ _ _ _)
       have q31 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q13 q15) q25 q30
       have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
       have q33 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl) q32
       have q34 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps)
       have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q34) rfl
       have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast L)) (@Cash.Proof.normAtom ℝ q4 w) q35
       have q37 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre C 1 Cash.Proof.eps)
       have q38 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q37 rfl
       have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 16) (@Cash.Proof.normAtom ℝ q4 C) q38
       have q40 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
       have q41 := Cash.Proof.normAdd _ _ _ _ _ q39 (@Cash.Proof.normAtom ℝ q4 W) q40
       have q42 := Cash.Proof.normAdd _ _ _ _ _ q41 (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       have q43 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)
       have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
       have q45 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre C 1 Cash.Proof.eps)
       have q46 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (Cash.Proof.preR (Nat.cast L) _ _ _ 1 q45) rfl
       have q47 := Cash.Proof.mulL _ _ _ _ _ _ q44 q46 (@Cash.Proof.ajs ℝ _ _ _)
       have q48 := Cash.Proof.preR (Nat.cast L) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q10)
       have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
       have q50 := Cash.Proof.mulL _ _ _ _ _ _ q47 q49 (@Cash.Proof.ajs ℝ _ _ _)
       have q51 := Cash.Proof.normMul _ _ _ _ _ q42 (@Cash.Proof.normAtom ℝ q4 (Nat.cast L)) q50
       let q52 := Cash.Proof.pre q2 1 Cash.Proof.eps
       have q53 := Cash.Proof.preL W _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q52)
       have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q53) rfl
       have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q28) rfl
       let q56 := Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre W 1 q52)
       let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
       let q58 := Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre W 1 q18)
       let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
       have q60 := Cash.Proof.mulR _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ q4 q57 q59)
       have q61 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q52)
       have q62 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q61) rfl
       have q63 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q52)
       have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
       let q65 := Cash.Proof.pre C 1 q52
       let q66 := Cash.Proof.pre (Nat.cast L) 1 q65
       let q67 := Cash.Proof.leaf ⟨16, 0, 0⟩ q66
       let q68 := Cash.Proof.pre (Nat.cast L) 1 q52
       let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
       have q70 := Cash.Proof.mulL _ _ _ _ _ _ q62 q64 (@Cash.Proof.ajs ℝ q4 q67 q69)
       have q71 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q18)
       have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
       have q73 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q18)
       have q74 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q73) rfl
       let q75 := Cash.Proof.pre C 1 q18
       let q76 := Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 q75)
       let q77 := Cash.Proof.pre (Nat.cast L) 1 q18
       let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
       have q79 := Cash.Proof.mulL _ _ _ _ _ _ q74 q72 (@Cash.Proof.aj ℝ q4 q76 q78)
       have q80 := Cash.Proof.mulR _ _ _ _ _ _ q70 q79 (@Cash.Proof.ajs ℝ _ _ _)
       have q81 := Cash.Proof.mulL _ _ _ _ _ _ q60 q80 (@Cash.Proof.both ℝ _ q57 q59 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q57 _) (@Cash.Proof.right1 ℝ _ q69 q67 q59 _ _ (@Cash.Proof.ajs ℝ _ q59 q67) (@Cash.Proof.aj ℝ _ q69 _))
         (@Cash.Proof.aj ℝ _ _ _))
       have q82 := Cash.Proof.normMul (budget C W * Nat.cast L) _ _ _ _ q51 (@Cash.Proof.normAdd ℝ _ g q2 _ _ _ (@Cash.Proof.normAtom ℝ q4 g) (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.ajs ℝ _ _ _)) q81
       have q83 := Cash.Proof.normAdd _ _ _ _ _ q36 q82 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q69 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q69 _)) (@Cash.Proof.aj ℝ _ _ _))
       have q84 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q37 rfl
       have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 C) q84
       have q86 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 g) (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.ajs ℝ _ _ _)
       have q87 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q52) rfl
       have q88 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q18) rfl
       have q89 := Cash.Proof.mulR _ _ _ _ _ _ q87 q88 (@Cash.Proof.aj ℝ _ _ _)
       have q90 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 8) q86 q89
       have q91 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (⟨16, 0, 0⟩) q61 rfl
       have q92 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (⟨16, 0, 0⟩) q73 rfl
       have q93 := Cash.Proof.mulR _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj ℝ _ _ _)
       have q94 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q65)
       have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) q94 rfl
       have q96 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q75)
       have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) q96 rfl
       have q98 := Cash.Proof.mulR _ _ _ _ _ _ q95 q97 (@Cash.Proof.ajs ℝ q4 q67 q76)
       have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsL ℝ q4 q65) rfl
       have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsL ℝ q4 q75) rfl
       have q101 := Cash.Proof.mulR _ _ _ _ _ _ q99 q100 (@Cash.Proof.aj ℝ _ _ _)
       let q102 := Cash.Proof.leaf ⟨0, 16, 0⟩ q65
       let q103 := Cash.Proof.leaf ⟨0, 16, 0⟩ q75
       have q104 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q76 q102) (Cash.Proof.node q67 q103)
       have q105 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q102 q76) (@Cash.Proof.ajs ℝ q4 q103 q67) q104
       have q106 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
         (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.normMul _ _ _ _ _ q85 q90 q93) (Cash.Proof.mulL _ _ _ _ _ _ q101 q98 q105)
       have q107 := Cash.Proof.normAdd _ _ _ _ _ q36 q106 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q67 q103 _ _ _ (@Cash.Proof.ajs ℝ _ _ q67) (@Cash.Proof.aj ℝ _ _ q103)) (@Cash.Proof.aj ℝ _ _ _))
       have q108 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ W _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast L)) (@Cash.Proof.normAtom ℝ q4 W) q15) q107 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q76 q102 _ _ _
         (@Cash.Proof.ajs ℝ _ _ q102) (@Cash.Proof.aj ℝ _ q76 _)) (@Cash.Proof.aj ℝ _ _ _))
       have q109 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast L) 1 q75) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
       have q110 := @Cash.Proof.cLeaf ℝ q4 q65 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
       have q111 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q112 := Cash.Proof.both _ _ _ _ _ _ _ q110 q111 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q113 := Cash.Proof.both _ _ _ _ _ _ _ q109 q112 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q114 := @Cash.Proof.cLeaf ℝ q4 q75 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
       have q115 := @Cash.Proof.cLeaf ℝ q4 q66 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
       have q116 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre w 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q117 := @Cash.Proof.both ℝ _ q67 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre w 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 16, 0⟩ q66) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast L) 1
         (Cash.Proof.pre w 1 Cash.Proof.eps))) Cash.Proof.z Cash.Proof.z Cash.Proof.z q115 q116 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q118 := Cash.Proof.both _ _ _ _ _ _ _ q117 q114 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q119 := Cash.Proof.both _ _ _ _ _ _ _ q113 q118 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       let q120 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
       let q121 := Cash.Proof.leaf ⟨16, 0, 0⟩ q65
       let q122 := Cash.Proof.node q120 q78
       have q123 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q78 q120) (@Cash.Proof.aj ℝ q4 q121 q122)
       let q124 := Cash.Proof.node q121 q122
       have q125 := Cash.Proof.both _ _ _ _ _ _ _ q109 q123 (@Cash.Proof.azl ℝ q4 q124)
       have q126 := Cash.Proof.left1 _ _ _ _ _ q125 (@Cash.Proof.aj ℝ q4 q57 q124)
       have q127 := @Cash.Proof.left0 ℝ _ q67 q59 (Cash.Proof.leaf ⟨0, 16, 0⟩ q66) Cash.Proof.z q59 q115 (@Cash.Proof.azl ℝ q4 q59)
       have q128 := Cash.Proof.both _ _ _ _ _ _ _ q127 q116 (@Cash.Proof.azr ℝ q4 q59)
       have q129 := Cash.Proof.left1 _ _ _ _ _ q128 (@Cash.Proof.aj ℝ q4 q69 q59)
       have q130 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q69 q59) (Cash.Proof.leaf ⟨16, 0, 0⟩ q75)
       have q131 := Cash.Proof.both _ _ _ _ _ _ _ q126 (Cash.Proof.right0 _ _ _ _ _ q129 q130) (@Cash.Proof.aj ℝ _ _ _)
       have q132 := Cash.Proof.normSub _ _ _ _ _ q83 (Cash.Proof.normNeg _ _ _ q108 q119) q131
       have q133 := @Cash.Proof.cLeaf ℝ q4 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q134 := @Cash.Proof.cLeaf ℝ q4 q65 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
       have q135 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q136 := @Cash.Proof.cLeaf ℝ q4 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q137 := Cash.Proof.both _ _ _ _ _ _ _ q135 q136 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q138 := Cash.Proof.both _ _ _ _ _ _ _ q134 q137 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q139 := Cash.Proof.both _ _ _ _ _ _ _ q133 q138 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q140 := @Cash.Proof.cLeaf ℝ q4 q75 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
       have q141 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q142 := @Cash.Proof.cLeaf ℝ q4 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
       have q144 := @Cash.Proof.both ℝ _ q69 q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ q68) q143 Cash.Proof.z Cash.Proof.z Cash.Proof.z q141 q142 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q145 := Cash.Proof.both _ _ _ _ _ _ _ q144 q140 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q146 := Cash.Proof.both _ _ _ _ _ _ _ q139 q145 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q147 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q132 q146) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         (@Cash.Proof.aj ℝ _ _ _))
       have q150 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 L hl
       have q151 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q152 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 1) q151
       have q153 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       have q154 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast L)) q152 q153
       have q155 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q9 (@Cash.Proof.azr ℝ _ _)) log
       have q156 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q52)
       have q157 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q33 q155 q156
       have q158 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q157 q21 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q16 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
       have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q52) rfl
       have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q18) rfl
       have q161 := Cash.Proof.mulR _ _ _ _ _ _ q159 q160 (@Cash.Proof.aj ℝ _ _ _)
       have q162 := Cash.Proof.mulR _ _ _ _ _ _ q64 q72 (@Cash.Proof.ajs ℝ q4 q69 q78)
       let q163 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
       have q164 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) q78
       have q165 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) q78) (Cash.Proof.node q69 q163)
       have q166 := Cash.Proof.both _ _ _ _ _ _ _ q164 (@Cash.Proof.ajs ℝ q4 q163 q69) q165
       have q167 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q154 q150) q158 (Cash.Proof.mulL _ _ _ _ _ _ q161 q162 q166)
       have q168 := @Cash.Proof.cLeaf ℝ q4 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q169 := @Cash.Proof.cLeaf ℝ q4 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q170 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
       have q171 := Cash.Proof.left1 _ _ _ _ _ q169 (@Cash.Proof.azr ℝ q4 q170)
       have q172 := Cash.Proof.left1 _ _ _ _ _ q171 (@Cash.Proof.aj ℝ q4 q102 q170)
       let q173 := Cash.Proof.node q102 q170
       have q174 := Cash.Proof.both _ _ _ _ _ _ _ q168 q172 (@Cash.Proof.azl ℝ q4 q173)
       let q175 := Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
       have q176 := Cash.Proof.left1 _ _ _ _ _ q174 (@Cash.Proof.aj ℝ q4 q175 q173)
       have q177 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q178 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q68) q143 q69 Cash.Proof.z q143 q177 (@Cash.Proof.azl ℝ q4 q143)
       let q179 := Cash.Proof.node q103 q163
       have q180 := Cash.Proof.both _ _ _ _ _ _ _ q178 (@Cash.Proof.aj ℝ q4 q103 q163) (@Cash.Proof.aj ℝ q4 q143 q179)
       have q181 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q175 q173) (Cash.Proof.node q143 q179)
       have q183 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q13 q15) q158 q60
       have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31, 0, 31⟩) (⟨31, 0, 31⟩) (@Cash.Proof.epsR ℝ q4 q56) (@Eq.refl Bool true)
       have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31, 0, 31⟩) (⟨31, 0, 31⟩) (@Cash.Proof.epsR ℝ q4 q58) (@Eq.refl Bool true)
       let q186 := Cash.Proof.leaf ⟨31, 0, 31⟩ q58
       have q187 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨31, 0, 31⟩ q56) q186
       have q188 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q183 (@Cash.Proof.hpos ℝ q4 (⟨31, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q184 q185 q187)
       have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR ℝ q4 q56) rfl
       have q190 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q13 q15) q155 q54
       have q191 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q190 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 31⟩) rfl) q189
       have q192 := @Cash.Proof.aLeaf ℝ q4 q56 (⟨1, 0, 31⟩) (⟨31, 0, 31⟩) (⟨1, 0, 0⟩) rfl
       have q193 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨31, 0, 31⟩ q56) q186 (Cash.Proof.leaf ⟨1, 0, 31⟩ q56) q57 (Cash.Proof.node q57 q186) q192 (@Cash.Proof.aj ℝ q4 q57 q186)
       have q194 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q191 q188 q193
       have q195 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
       have q196 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ C _ _ _ _ (@Cash.Proof.normAtom ℝ q4 C) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q151) (@Cash.Proof.ajs ℝ _ _ _)) (Fuel.big fuel)
       have q197 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q196 (Cash.Proof.right0 _ _ _ _ _ q151 q195)
       have q198 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
       have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
       have q200 := Cash.Proof.mulR _ _ _ _ _ _ q198 q199 (@Cash.Proof.aj ℝ _ _ _)
       have q201 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q197 q158 q200
       have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q65) rfl
       have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q75) rfl
       have q204 := Cash.Proof.mulL _ _ _ _ _ _ q202 q203 (@Cash.Proof.aj ℝ _ q121 _)
       have q205 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q201 (@Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl) q204
       have q206 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q205 q21 (@Cash.Proof.both ℝ _ q121 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q121 _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       have q207 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q194 q206 (@Cash.Proof.both ℝ _ q57 q186 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q121 q57 _ _ (@Cash.Proof.ajs ℝ _ q57 _) (@Cash.Proof.aj ℝ _ _ q121))
         (@Cash.Proof.aj ℝ _ q186 _) (@Cash.Proof.aj ℝ _ _ _))
       have q208 := @Cash.Proof.left0 ℝ _ q102 q170 q121 Cash.Proof.z q170 q110 (@Cash.Proof.azl ℝ q4 q170)
       have q209 := @Cash.Proof.cLeaf ℝ q4 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q210 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q56) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q57 Cash.Proof.z Cash.Proof.z Cash.Proof.z q16 q209
         (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q211 := Cash.Proof.both _ _ _ _ _ _ _ q210 q208 (@Cash.Proof.azl ℝ q4 q170)
       have q212 := @Cash.Proof.aLeaf ℝ q4 q58 (⟨0, 1, 0⟩) (⟨31, 0, 31⟩) (⟨0, 1, 31⟩) rfl
       have q213 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q214 := Cash.Proof.both _ _ _ _ _ _ _ q114 q213 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       let q215 := Cash.Proof.leaf ⟨0, 1, 31⟩ q58
       have q216 := Cash.Proof.both _ _ _ _ _ _ _ q212 q214 (@Cash.Proof.azr ℝ q4 q215)
       have q217 := Cash.Proof.both _ _ _ _ _ _ _ q211 q216 (@Cash.Proof.aj ℝ q4 q170 q215)
       have q220 := fun (q1 : ¬q2 ≤ Nat.cast L * w + budget C W * Nat.cast L * (g + q2) - (Nat.cast L * W + (Nat.cast L * w + (Nat.cast L - 1) * (2 * C * t)))) => have q148 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q147
         (@Cash.Proof.negLE ℝ _ q2 _ q1) :); have q149 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q33 q148 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         (@Cash.Proof.aj ℝ _ _ _)) :); have q182 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q149 q167 (Cash.Proof.both _ _ _ _ _ _ _ q176 q180 q181) :);
         have q218 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q182 q207 q217 :); have q219 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q31 q218 (@Cash.Proof.both ℝ _ q120 _ q170 q215 _ _ _ q135
         (@Cash.Proof.cLeaf ℝ _ q58 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q219 :)
       exact Classical.byContradiction q220)
    · simp only [map_sum,map_smul]
      refine Prefix.of_rows hm ?_ f (fun i => row i v hv)
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       let q3 := rexp (-t)
       let q4 := rexp (-4 * g)
       let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       let q7 := Cash.Proof.pre (Real.log (Nat.cast L)) 1 Cash.Proof.eps
       let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
       have q9 := @Cash.Proof.normAtom ℝ q6 (Real.log (Nat.cast L))
       have q10 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast L)) q9
       have q11 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q12 : ℝ := Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps
       let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
       have q14 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q6 q13)
       have q15 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
       have q16 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q17 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q19 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q20 := Cash.Proof.both _ _ _ _ _ _ _ q11 q19 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q21 := @Cash.Proof.sendCmp ℝ q6 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 L hl
       have q22 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q13 _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) q16) (@Cash.Proof.ajs ℝ _ q13 _)) q21
       have q23 := Cash.L.negD _ _ 6 q18 (Cash.L.negD _ _ 5 q20 (Cash.L.packD _ _ q22))
       have q25 := fun (q5 : Cash.L.D q8 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q14 (@Cash.Proof.azr ℝ q6 q8) _ 1 5 _ (@Cash.L.topD ℝ q6 q13) q15 q23 q5 rfl
       have q26 := @Cash.L.unpackD ℝ q6 q8 Cash.Proof.Kind.ge (Cash.L.refute _ _ q25)
       have q27 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
       have q28 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
       have q29 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q30 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
       have q31 := Cash.L.log2Upper _ _ q28 (Cash.Proof.left1 _ _ _ _ _ q29 q30)
       have q32 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q33 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
       have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q33 rfl
       have q35 := Cash.Proof.mulL _ _ _ _ _ _ q32 q34 (@Cash.Proof.aj ℝ _ _ _)
       have q36 := Cash.L.posScaleD _ _ _ 1 q27 q35 (Cash.L.packD _ _ q31)
       have q37 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q36
       have q38 := @Cash.Proof.hpos ℝ q6 (⟨219404835699632879, 0, 174999999⟩) rfl
       have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨219404835699632879, 0, 174999999⟩) (⟨219404835699632879, 0, 174999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨219404835699632879, 0, 174999999⟩) (⟨0, 12661370564, 6⟩) q33 rfl
       have q41 := Cash.Proof.mulL _ _ _ _ _ _ q39 q40 (@Cash.Proof.aj ℝ _ _ _)
       let q43 := Cash.Proof.pre q3 1 q12
       let q44 := Cash.Proof.leaf ⟨4, 0, 0⟩ q43
       let q45 := Cash.Proof.pre (Cash.L.Lg q44) 1 Cash.Proof.eps
       let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
       let q47 := Cash.Proof.pre q3 1 Cash.Proof.eps
       let q48 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q47)) 1 Cash.Proof.eps
       let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
       let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
       let q51 := Cash.Proof.node q49 q50
       let q52 := Cash.Proof.node q46 q51
       have q53 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q12)
       have q54 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q53 rfl
       have q55 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ q47)
       let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
       have q57 := @Cash.Proof.cLeaf ℝ q6 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q58 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q59 := @Cash.Proof.both ℝ _ q49 q50 q56 q8 Cash.Proof.z Cash.Proof.z Cash.Proof.z q57 q58 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q60 := @Cash.Proof.left1 ℝ _ q46 q51 (Cash.Proof.node q56 q8) Cash.Proof.z q46 q59 (@Cash.Proof.azr ℝ q6 q46)
       have q61 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q55 q10 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q44) q54 (@Cash.Proof.aj ℝ q6 q56 q8) q60
       have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q43) (@Eq.refl Bool true)
       let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
       have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
       have q66 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
         (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-t)))
       have q69 := fun (q67 : Cash.L.D q13 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q14 (@Cash.Proof.azr ℝ q6 q8) _ 1 5 _ q67 q15 q23 (@Cash.L.topD ℝ q6 q8) rfl
       have q71 := fun (q63 : Cash.L.D q64 6) => Cash.L.Product.conflict _ _ _ q65 1 _ _ (Cash.L.packD _ _ q66) (Cash.L.refute _ _ q69) q63 rfl
       have q72 := @Cash.L.weaken ℝ _ q64 1 3 rfl (Cash.L.refute _ _ q71)
       have q73 := @Cash.L.posScaleD ℝ _ q64 q44 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) 3 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q62 q72
       have q74 := fun (q42 : Cash.L.D q52 3) => Cash.L.orClash _ _ _ _ q61 q73 q42
       have q75 := @Cash.L.unpackD ℝ q6 q52 Cash.Proof.Kind.eq (Cash.L.refute _ _ q74)
       have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 6⟩) (⟨0, 1, 6⟩) (@Cash.Proof.epsR ℝ q6 q45) (@Eq.refl Bool true)
       have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR ℝ q6 q48) (@Eq.refl Bool true)
       have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
       let q79 := Cash.Proof.leaf ⟨1, 0, 6⟩ q48
       let q80 := Cash.Proof.leaf ⟨1, 0, 6⟩ q7
       have q81 := Cash.Proof.mulL _ _ _ _ _ _ q77 q78 (@Cash.Proof.aj ℝ q6 q79 q80)
       let q82 := Cash.Proof.leaf ⟨0, 1, 6⟩ q45
       have q83 := @Cash.Proof.aj ℝ q6 q82 (Cash.Proof.node q79 q80)
       have q84 := Cash.Proof.heqMul _ _ _ q75 (Cash.Proof.mulL _ _ _ _ _ _ q76 q81 q83)
       let q85 := Cash.Proof.pre g 1 Cash.Proof.eps
       let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
       have q87 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 g) q9 (@Cash.Proof.ajs ℝ q6 q86 q8)
       have q88 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q7) rfl
       have q89 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q85) rfl
       have q90 := Cash.Proof.mulR _ _ _ _ _ _ q88 q89 (@Cash.Proof.aj ℝ _ _ _)
       have q91 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 8) q87 q90
       have q92 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
       have q93 := @Cash.Proof.cLeaf ℝ q6 q85 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
       have q94 := Cash.Proof.both _ _ _ _ _ _ _ q92 q93 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       let q95 := Cash.Proof.pre (Real.log q3) 1 Cash.Proof.eps
       have q96 := @Cash.Proof.cLeaf ℝ q6 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Real.log q3)) q96
       have q98 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ q7) (Cash.Proof.leaf ⟨0, 8, 0⟩ q85)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q95)
       have q99 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q91 q94) q97 q98
       have q100 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q99 (And.right (Cash.L.Rules.exp (-t)))
       have q101 := @Cash.Proof.cLeaf ℝ q6 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q102 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
       have q103 := @Cash.Proof.cLeaf ℝ q6 q85 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
       have q104 := Cash.Proof.both _ _ _ _ _ _ _ q102 q103 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q105 := Cash.Proof.both _ _ _ _ _ _ _ q101 q104 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
       have q107 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q106 (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ q7) (Cash.Proof.leaf ⟨8, 0, 0⟩ q85))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q105 (Cash.L.packD _ _ q100))
       have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 6⟩) (⟨0, 1, 6⟩) (@Cash.Proof.epsR ℝ q6 q95) rfl
       have q109 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨0, 1, 6⟩) (⟨0, 8, 6⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
       have q110 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨0, 1, 6⟩) (⟨0, 8, 6⟩) (@Cash.Proof.epsR ℝ q6 q85) rfl
       have q111 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ _ _ _)
       let q112 := Cash.Proof.leaf ⟨0, 1, 6⟩ q95
       let q113 := Cash.Proof.leaf ⟨0, 8, 6⟩ q85
       have q114 := @Cash.Proof.aj ℝ q6 q112 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 6⟩ q7) q113)
       have q115 := Cash.Proof.heqMul _ _ _ q107 (Cash.Proof.mulL _ _ _ _ _ _ q108 q111 q114)
       have q116 := @Cash.Proof.aLeaf ℝ q6 q7 (⟨1, 0, 6⟩) (⟨0, 8, 6⟩) (⟨0, 1, 0⟩) rfl
       let q117 := Cash.Proof.node q50 q113
       have q118 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 8, 6⟩ q7) q113 q80 q50 q117 q116 (@Cash.Proof.aj ℝ q6 q50 q113)
       have q119 := Cash.Proof.left1 _ _ _ _ _ q118 (@Cash.Proof.aj ℝ q6 q79 q117)
       let q120 := Cash.Proof.node q82 q112
       have q121 := @Cash.Proof.aj ℝ q6 q120 (Cash.Proof.node q79 q117)
       have q122 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q82 q112) q119 q121
       have q123 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q37 q38 q41) (Cash.Proof.hadd _ _ _ _ _ q84 q115 q122) (@Cash.Proof.both ℝ _ _ _ q120 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q120)
         (@Cash.Proof.right0 ℝ _ q79 q117 _ _ _ (@Cash.Proof.aj ℝ _ _ q79) (@Cash.Proof.aj ℝ _ _ q117)) (@Cash.Proof.aj ℝ _ _ _))
       have q124 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
       have q125 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
       have q126 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
       have q127 := Cash.L.log2Lower _ _ q28 (Cash.Proof.left0 _ _ _ _ _ q125 q126)
       have q128 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q129 := Cash.Proof.both _ _ _ _ _ _ _ q125 q128 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q130 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q33 rfl
       have q132 := Cash.Proof.mulL _ _ _ _ _ _ q130 q131 (@Cash.Proof.aj ℝ _ _ _)
       have q133 := Cash.L.posScaleD _ _ _ 2 q124 q132 (Cash.L.negD _ _ 1 q129 (Cash.L.packD _ _ q127))
       have q134 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
       have q135 := Cash.Proof.both _ _ _ _ _ _ _ q16 q134 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q136 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q135 q133)
       have q137 := @Cash.Proof.hpos ℝ q6 (⟨219404832499632879, 0, 174999999⟩) rfl
       have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨219404832499632879, 0, 174999999⟩) (⟨0, 219404832499632879, 174999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q139 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨219404832499632879, 0, 174999999⟩) (⟨12661370562, 0, 6⟩) q33 rfl
       have q140 := Cash.Proof.mulL _ _ _ _ _ _ q138 q139 (@Cash.Proof.aj ℝ _ _ _)
       let q142 := Cash.Proof.node q106 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q49)
       have q143 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q47) rfl
       have q144 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q145 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       have q146 := Cash.L.assemble _ _ _ _ _ _ q28 q28 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q144 q145
       have q147 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 (Real.log q3))
       have q148 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q106
       have q149 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q150 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q56 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q56 q149 (@Cash.Proof.azl ℝ q6 q56)
       have q151 := Cash.Proof.both _ _ _ _ _ _ _ q101 q150 (@Cash.Proof.azl ℝ q6 q56)
       have q152 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q146 q147 q55 q143 q148 q151
       have q153 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q154 := Cash.Proof.both _ _ _ _ _ _ _ q153 q57 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q155 := Cash.Proof.both _ _ _ _ _ _ _ q96 q154 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q47) rfl
       have q157 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q156 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.packD _ _ q66))
       have q159 := fun (q141 : Cash.L.D q142 3) => Cash.L.orClash _ _ _ _ q152 q157 (Cash.L.negD _ _ _ q155 q141)
       have q160 := @Cash.L.unpackD ℝ q6 q142 Cash.Proof.Kind.eq (Cash.L.refute _ _ q159)
       have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR ℝ q6 q95) rfl
       have q162 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 6⟩) (⟨2, 0, 6⟩) q33 rfl
       have q163 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) (@Cash.Proof.epsR ℝ q6 q48) rfl
       let q164 := Cash.Proof.leaf ⟨0, 1, 6⟩ q48
       have q165 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 6⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q164
       let q166 := Cash.Proof.leaf ⟨1, 0, 6⟩ q95
       have q167 := @Cash.Proof.aj ℝ q6 q166 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 6⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q164)
       have q168 := Cash.Proof.mulL _ _ _ _ _ _ q161 (Cash.Proof.mulL _ _ _ _ _ _ q162 q163 q165) q167
       have q169 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 219404832499632879, 174999999⟩ Cash.Proof.eps) q166
       have q170 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨12661370562, 0, 6⟩) (⟨2, 0, 6⟩) (⟨12661370564, 0, 6⟩) rfl
       have q171 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨12661370564, 0, 6⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q164
       let q172 := Cash.Proof.node (Cash.Proof.leaf ⟨12661370564, 0, 6⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q164
       have q173 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 219404832499632879, 174999999⟩ Cash.Proof.eps) q166) q172
       have q174 := Cash.Proof.both _ _ _ _ _ _ _ q169 (Cash.Proof.right0 _ _ _ _ _ q170 q171) q173
       have q175 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q136 q137 q140) (Cash.Proof.heqMul _ _ _ q160 q168) q174
       let q177 := Cash.Proof.pre (Real.log q4) 1 Cash.Proof.eps
       let q178 := Cash.Proof.leaf ⟨0, 1, 0⟩ q177
       let q179 := Cash.Proof.node q46 q178
       have q180 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q62 (@Cash.L.topD ℝ q6 q64)
       have q181 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
         (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-4 * g)))
       have q182 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ q3 _ _ _ (@Cash.Proof.normNat ℝ _ 4) (@Cash.Proof.normAtom ℝ q6 q3) q143) (@Cash.Proof.normAtom ℝ q6 (Nat.cast L)) q54
       let q183 := Cash.Proof.pre q4 1 Cash.Proof.eps
       have q184 := @Cash.Proof.cLeaf ℝ q6 q183 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q185 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q184
       let q186 := Cash.Proof.leaf ⟨0, 1, 0⟩ q183
       have q187 := Cash.Proof.normSub _ _ _ _ _ q182 q185 (@Cash.Proof.aj ℝ q6 q44 q186)
       have q189 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q43) rfl
       have q190 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q6 q183) (@Eq.refl Bool true)
       let q191 := Cash.Proof.leaf ⟨0, 1, 3⟩ q183
       have q192 := Cash.Proof.mulL _ _ _ _ _ _ q189 q190 (@Cash.Proof.aj ℝ q6 q64 q191)
       have q194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q183) rfl
       have q195 := @Cash.Proof.mulL ℝ _ q64 q191 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q44 q186 (Cash.Proof.node q44 q186) q62 q194 (@Cash.Proof.aj ℝ q6 q44 q186)
       have q197 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 (Real.log q4))
       have q198 := @Cash.Proof.cLeaf ℝ q6 q183 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q199 := @Cash.Proof.left1 ℝ _ q44 q186 (Cash.Proof.leaf ⟨1, 0, 0⟩ q183) Cash.Proof.z q44 q198 (@Cash.Proof.azr ℝ q6 q44)
       have q200 := @Cash.Proof.cLeaf ℝ q6 q177 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q201 := Cash.Proof.left1 _ _ _ _ _ q200 (@Cash.Proof.azr ℝ q6 q46)
       have q205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR ℝ q6 q45) rfl
       have q206 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) (@Cash.Proof.epsR ℝ q6 q177) rfl
       let q207 := Cash.Proof.leaf ⟨1, 0, 6⟩ q45
       have q208 := @Cash.Proof.aj ℝ q6 q207 (Cash.Proof.leaf ⟨0, 1, 6⟩ q177)
       have q210 := @Cash.Proof.cLeaf ℝ q6 q85 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
       have q211 := Cash.Proof.both _ _ _ _ _ _ _ q16 q210 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q212 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
       have q213 := @Cash.Proof.cLeaf ℝ q6 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q214 := Cash.Proof.both _ _ _ _ _ _ _ q212 q213 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q215 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
       have q216 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 32) q215
       have q217 := @Cash.Proof.ajs ℝ q6 q86 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
       have q218 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 g) q216 q217
       have q219 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q218 hg
       have q220 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q221 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q6 q85) rfl
       have q222 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q85)
       have q223 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q220 q221 q222) (Cash.L.negD _ _ 5 q214 (Cash.L.packD _ _ q219))
       have q224 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q85)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q211 q223)
       have q225 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨128, 0, 6⟩) (⟨0, 128, 6⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨128, 0, 6⟩) (⟨4, 0, 6⟩) (@Cash.Proof.epsR ℝ q6 q85) rfl
       have q227 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 128, 6⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 6⟩ q85)
       have q228 := Cash.Proof.hmul _ _ _ _ _ q224 (@Cash.Proof.hpos ℝ q6 (⟨128, 0, 6⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q225 q226 q227)
       have q229 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
       have q230 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 4) q229
       have q231 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q6 q85) rfl
       have q232 := Cash.Proof.normMul _ _ _ _ _ q230 (@Cash.Proof.normAtom ℝ q6 g) q231
       have q233 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 4, 0⟩ q85) q178
       have q234 := @Cash.Proof.cLeaf ℝ q6 q177 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q235 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Real.log q4)) q234
       have q236 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q232 q235 q233) (And.right (Cash.L.Rules.exp (-4 * g)))
       have q237 := @Cash.Proof.cLeaf ℝ q6 q85 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
       have q238 := Cash.Proof.both _ _ _ _ _ _ _ q237 q200 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q239 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q85) rfl
       have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q6 q177) rfl
       have q241 := Cash.Proof.mulL _ _ _ _ _ _ q239 q240 (@Cash.Proof.aj ℝ _ q86 _)
       have q242 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 3⟩) rfl) q241 (Cash.L.negD _ _ 4 q238 (Cash.L.packD _ _ q236))
       have q243 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q86 (Cash.Proof.leaf ⟨1, 0, 3⟩ q177)) Cash.Proof.Kind.eq q242
       have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 6⟩) (⟨4, 0, 6⟩) (@Cash.Proof.epsR ℝ q6 q85) rfl
       have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR ℝ q6 q177) rfl
       have q246 := Cash.Proof.mulL _ _ _ _ _ _ q244 q245 (@Cash.Proof.aj ℝ _ _ _)
       have q247 := @Cash.Proof.aLeaf ℝ q6 q85 (⟨4, 0, 6⟩) (⟨4, 0, 6⟩) (⟨8, 0, 6⟩) rfl
       let q248 := Cash.Proof.leaf ⟨8, 0, 6⟩ q85
       let q249 := Cash.Proof.leaf ⟨1, 0, 6⟩ q177
       have q250 := Cash.Proof.right0 _ _ _ _ _ q247 (@Cash.Proof.aj ℝ q6 q248 q249)
       have q251 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 128, 6⟩ Cash.Proof.eps) (Cash.Proof.node q248 q249)
       have q252 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q228 (Cash.Proof.heqMul _ _ _ q243 q246) (Cash.Proof.left1 _ _ _ _ _ q250 q251)
       have q254 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨0, 219404832499632879, 174999999⟩) (⟨0, 128, 6⟩) (⟨0, 219404835699632879, 174999999⟩) rfl
       let q255 := Cash.Proof.node q207 q166
       have q256 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 219404835699632879, 174999999⟩ Cash.Proof.eps) q255
       have q257 := Cash.Proof.both _ _ _ _ _ _ _ q254 (@Cash.Proof.ajs ℝ q6 q166 q207) q256
       have q258 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 219404835699632879, 174999999⟩ Cash.Proof.eps) q255) (Cash.Proof.node q172 q248)
       have q259 := Cash.Proof.both _ _ _ _ _ _ _ q257 (@Cash.Proof.aj ℝ q6 q172 q248) q258
       have q261 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨219404835699632879, 0, 174999999⟩) (⟨0, 219404835699632879, 174999999⟩) rfl
       have q262 := @Cash.Proof.cLeaf ℝ q6 q45 (⟨0, 1, 6⟩) (⟨1, 0, 6⟩) rfl
       have q263 := @Cash.Proof.cLeaf ℝ q6 q95 (⟨0, 1, 6⟩) (⟨1, 0, 6⟩) rfl
       have q264 := @Cash.Proof.both ℝ _ q82 q112 q207 q166 Cash.Proof.z Cash.Proof.z Cash.Proof.z q262 q263 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q265 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨219404835699632879, 0, 174999999⟩ Cash.Proof.eps) q120 (Cash.Proof.leaf ⟨0, 219404835699632879, 174999999⟩ Cash.Proof.eps) q255 Cash.Proof.z Cash.Proof.z Cash.Proof.z q261 q264
         (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q266 := @Cash.Proof.cLeaf ℝ q6 q85 (⟨0, 8, 6⟩) (⟨8, 0, 6⟩) rfl
       have q267 := @Cash.Proof.left1 ℝ _ q50 q113 q248 Cash.Proof.z q50 q266 (@Cash.Proof.azr ℝ q6 q50)
       have q268 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 12661370564, 6⟩) (⟨12661370564, 0, 6⟩) rfl
       have q269 := @Cash.Proof.cLeaf ℝ q6 q48 (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) rfl
       have q270 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 12661370564, 6⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q79 (Cash.Proof.leaf ⟨12661370564, 0, 6⟩ (Cash.Proof.pre (Cash.L.Lg
         (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q164 Cash.Proof.z Cash.Proof.z Cash.Proof.z q268 q269 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q271 := Cash.Proof.both _ _ _ _ _ _ _ q270 q267 (@Cash.Proof.azl ℝ q6 q50)
       have q272 := Cash.Proof.both _ _ _ _ _ _ _ q265 q271 (@Cash.Proof.azl ℝ q6 q50)
       have q274 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q276 := fun (q1 : ¬4 * q3 * Nat.cast L ≤ q4) => have q188 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q187 (@Cash.Proof.negLE ℝ _ _ q4 q1) :); have q193 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6
         (⟨1, 0, 3⟩) rfl) q192 (Cash.L.packD _ _ q188) :); have q196 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q195 q193 :); have q203 := (fun (q176 : Cash.L.D q179 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
         (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q44) q197 q199 q201 _ 1 _ _ q180 (Cash.L.packD _ _ q181) q196 q176 (@Eq.refl Bool true) :); have q204 := (@Cash.L.unpackD ℝ q6 q179 Cash.Proof.Kind.gt (Cash.L.refute _ _ q203) :);
         have q209 := (Cash.Proof.hmul _ _ _ _ _ q204 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 6⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q205 q206 q208) :); have q253 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q209 q252
         (@Cash.Proof.both ℝ _ q207 _ _ _ _ q248 _ (@Cash.Proof.ajs ℝ _ q207 _) (@Cash.Proof.right1 ℝ _ q248 q249 _ _ q248 (@Cash.Proof.cLeaf ℝ _ q177 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q248)) (@Cash.Proof.aj ℝ _ _ q248)) :);
         have q260 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q175 q253 q259 :); have q273 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q123 q260 q272 :);
         have q275 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q273 q274 :); (Cash.Proof.hfalse q275 :)
       exact Classical.byContradiction q276)
  · rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q3 := rexp (-(g + 1))
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q6 := Cash.Proof.pre (Real.log (Nat.cast L)) 1 Cash.Proof.eps
     let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
     have q8 := @Cash.Proof.normAtom ℝ q5 (Real.log (Nat.cast L))
     have q9 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) q8
     have q10 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q11 : ℝ := Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps
     let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     have q13 := Cash.Proof.left0 _ _ _ _ _ q10 (@Cash.Proof.azl ℝ q5 q12)
     have q14 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
     have q15 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q18 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := Cash.Proof.both _ _ _ _ _ _ _ q10 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q20 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 L hl
     have q21 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q12 _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) q15) (@Cash.Proof.ajs ℝ _ q12 _)) q20
     have q22 := Cash.L.negD _ _ 6 q17 (Cash.L.negD _ _ 5 q19 (Cash.L.packD _ _ q21))
     have q24 := fun (q4 : Cash.L.D q7 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q9 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q13 (@Cash.Proof.azr ℝ q5 q7) _ 1 5 _ (@Cash.L.topD ℝ q5 q12) q14 q22 q4 rfl
     have q25 := @Cash.L.unpackD ℝ q5 q7 Cash.Proof.Kind.ge (Cash.L.refute _ _ q24)
     have q26 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
     have q27 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q28 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q29 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have q30 := Cash.L.log2Upper _ _ q27 (Cash.Proof.left1 _ _ _ _ _ q28 q29)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q32 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q32 rfl
     have q34 := Cash.Proof.mulL _ _ _ _ _ _ q31 q33 (@Cash.Proof.aj ℝ _ _ _)
     have q35 := Cash.L.posScaleD _ _ _ 1 q26 q34 (Cash.L.packD _ _ q30)
     have q36 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q35
     have q37 := @Cash.Proof.hpos ℝ q5 (⟨384027293324632879, 0, 149999999⟩) rfl
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨384027293324632879, 0, 149999999⟩) (⟨384027293324632879, 0, 149999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨384027293324632879, 0, 149999999⟩) (⟨0, 11080685282, 2⟩) q32 rfl
     have q40 := Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@Cash.Proof.aj ℝ _ _ _)
     let q42 := Cash.Proof.pre (rexp (-t)) 1 Cash.Proof.eps
     let q43 := Cash.Proof.pre (Nat.cast L) 1 q42
     let q44 := Cash.Proof.leaf ⟨4, 0, 0⟩ q43
     let q45 := Cash.Proof.pre (Cash.L.Lg q44) 1 Cash.Proof.eps
     let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
     let q47 := Cash.Proof.pre (Real.log (rexp (-t))) 1 Cash.Proof.eps
     let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
     let q49 := Cash.Proof.node q46 q48
     let q50 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q11)) 1 Cash.Proof.eps
     let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
     let q52 := Cash.Proof.node q49 q51
     have q53 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ q11)
     have q54 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q42)
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q54 rfl
     have q56 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp (-t))) (@Cash.Proof.normAtom ℝ q5 (Real.log (rexp (-t))))
     let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
     let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
     have q59 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q60 := Cash.Proof.left1 _ _ _ _ _ q59 (@Cash.Proof.azr ℝ q5 q46)
     have q61 := @Cash.Proof.cLeaf ℝ q5 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q62 := @Cash.Proof.both ℝ _ q49 q51 q58 q57 q46 Cash.Proof.z q46 q60 q61 (@Cash.Proof.azr ℝ q5 q46)
     have q63 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q53 q56 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q44) q55 (@Cash.Proof.ajs ℝ q5 q57 q58) q62
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q43) (@Eq.refl Bool true)
     let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
     have q70 := fun (q68 : Cash.L.D q12 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q9 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q13 (@Cash.Proof.azr ℝ q5 q7) _ 1 5 _ q68 q14 q22 (@Cash.L.topD ℝ q5 q7) rfl
     have q71 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp (-t))) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-t)))
     have q73 := fun (q65 : Cash.L.D q66 6) => Cash.L.Product.conflict _ _ _ q67 _ 1 _ (Cash.L.refute _ _ q70) (Cash.L.packD _ _ q71) q65 rfl
     have q74 := @Cash.L.weaken ℝ _ q66 1 3 rfl (Cash.L.refute _ _ q73)
     have q75 := @Cash.L.posScaleD ℝ _ q66 q44 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) 3 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q64 q74
     have q76 := fun (q41 : Cash.L.D q52 3) => Cash.L.orClash _ _ _ _ q63 q75 q41
     have q77 := @Cash.L.unpackD ℝ q5 q52 Cash.Proof.Kind.eq (Cash.L.refute _ _ q76)
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) (@Cash.Proof.epsR ℝ q5 q50) rfl
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 5⟩) (⟨0, 1, 5⟩) (@Cash.Proof.epsR ℝ q5 q45) (@Eq.refl Bool true)
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) (@Cash.Proof.epsR ℝ q5 q47) rfl
     let q81 := Cash.Proof.leaf ⟨0, 1, 5⟩ q45
     let q82 := Cash.Proof.leaf ⟨1, 0, 5⟩ q47
     have q83 := Cash.Proof.mulL _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj ℝ q5 q81 q82)
     have q84 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q81 q82) (Cash.Proof.leaf ⟨1, 0, 5⟩ q50)
     have q85 := Cash.Proof.heqMul _ _ _ q77 (Cash.Proof.mulL _ _ _ _ _ _ q83 q78 q84)
     let q86 := Cash.Proof.pre g 1 Cash.Proof.eps
     let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
     have q88 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) q8 (@Cash.Proof.ajs ℝ q5 q87 q7)
     have q89 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q86) rfl
     have q91 := Cash.Proof.mulR _ _ _ _ _ _ q89 q90 (@Cash.Proof.aj ℝ _ _ _)
     have q92 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 8) q88 q91
     have q93 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     have q94 := @Cash.Proof.cLeaf ℝ q5 q86 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     have q95 := Cash.Proof.both _ _ _ _ _ _ _ q93 q94 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q96 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Real.log (rexp (-t)))) q96
     have q98 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ q6) (Cash.Proof.leaf ⟨0, 8, 0⟩ q86)) q48
     have q99 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q92 q95) q97 q98
     have q100 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q99 (And.right (Cash.L.Rules.exp (-t)))
     have q101 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     have q102 := @Cash.Proof.cLeaf ℝ q5 q86 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     have q103 := Cash.Proof.both _ _ _ _ _ _ _ q101 q102 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q104 := Cash.Proof.both _ _ _ _ _ _ _ q59 q103 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q105 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q58 (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ q6) (Cash.Proof.leaf ⟨8, 0, 0⟩ q86))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q104 (Cash.L.packD _ _ q100))
     have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 5⟩) (⟨0, 1, 5⟩) (@Cash.Proof.epsR ℝ q5 q47) rfl
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨0, 1, 5⟩) (⟨0, 4, 2⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
     have q108 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨0, 1, 5⟩) (⟨0, 4, 2⟩) (@Cash.Proof.epsR ℝ q5 q86) rfl
     have q109 := Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj ℝ _ _ _)
     have q110 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 5⟩ q47) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 2⟩ q6) (Cash.Proof.leaf ⟨0, 4, 2⟩ q86))
     have q111 := Cash.Proof.heqMul _ _ _ q105 (Cash.Proof.mulL _ _ _ _ _ _ q106 q109 q110)
     have q112 := Cash.Proof.hadd _ _ _ _ _ q85 q111 (@Cash.Proof.both ℝ _ _ _ _ _ q81 _ _ (@Cash.Proof.left1 ℝ _ q81 q82 _ _ q81 (@Cash.Proof.cLeaf ℝ _ q47 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q81)) (@Cash.Proof.aj ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ q81 _))
     have q113 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q36 q37 q40) q112 (@Cash.Proof.both ℝ _ _ _ q81 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q81) (@Cash.Proof.right0 ℝ _ _ _ _ _ _
       (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     let q115 := Cash.Proof.pre (Nat.cast L) 2 q42
     let q116 := Cash.Proof.leaf ⟨4, 0, 0⟩ q115
     let q117 := Cash.Proof.pre (Cash.L.Lg q116) 1 Cash.Proof.eps
     let q118 := Cash.Proof.node q46 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q117) q7)
     have q119 := Cash.Proof.preB (Nat.cast L) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 q42)
     have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q119 rfl
     have q121 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q122 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q117
     have q124 := Cash.Proof.left1 _ _ _ _ _ q122 (@Cash.Proof.azr ℝ q5 q123)
     have q125 := Cash.Proof.both _ _ _ _ _ _ _ q121 q124 (@Cash.Proof.azl ℝ q5 q123)
     have q126 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q9 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q44) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q116) q120 (@Cash.Proof.ajs ℝ q5 q7 q46) q125
     have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q115) (@Eq.refl Bool true)
     let q129 := Cash.Proof.leaf ⟨1, 0, 0⟩ q115
     have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
     have q132 := fun (q128 : Cash.L.D q129 6) => Cash.L.Product.conflict _ _ _ q130 _ _ _ (Cash.L.refute _ _ q70) (Cash.L.refute _ _ q73) q128 (@Eq.refl Bool true)
     have q133 := @Cash.L.weaken ℝ _ q129 1 3 rfl (Cash.L.refute _ _ q132)
     have q134 := @Cash.L.posScaleD ℝ _ q129 q116 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) 3 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q127 q133
     have q135 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q136 := @Cash.Proof.cLeaf ℝ q5 q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q137 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q138 := Cash.Proof.both _ _ _ _ _ _ _ q136 q137 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q139 := Cash.Proof.both _ _ _ _ _ _ _ q135 q138 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q141 := fun (q114 : Cash.L.D q118 3) => Cash.L.orClash _ _ _ _ q126 q134 (Cash.L.negD _ _ _ q139 q114)
     have q142 := @Cash.L.unpackD ℝ q5 q118 Cash.Proof.Kind.eq (Cash.L.refute _ _ q141)
     have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@Cash.Proof.epsR ℝ q5 q45) rfl
     have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) (@Cash.Proof.epsR ℝ q5 q117) rfl
     have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
     have q146 := Cash.Proof.mulL _ _ _ _ _ _ q144 q145 (@Cash.Proof.aj ℝ _ _ _)
     let q147 := Cash.Proof.leaf ⟨1, 0, 5⟩ q45
     let q148 := Cash.Proof.leaf ⟨0, 1, 5⟩ q117
     let q149 := Cash.Proof.leaf ⟨1, 0, 5⟩ q6
     have q150 := @Cash.Proof.aj ℝ q5 q147 (Cash.Proof.node q148 q149)
     have q151 := Cash.Proof.heqMul _ _ _ q142 (Cash.Proof.mulL _ _ _ _ _ _ q143 q146 q150)
     have q152 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
     have q153 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q154 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q155 := Cash.L.log2Lower _ _ q27 (Cash.Proof.left0 _ _ _ _ _ q153 q154)
     have q156 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q157 := Cash.Proof.both _ _ _ _ _ _ _ q153 q156 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q158 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q32 rfl
     have q160 := Cash.Proof.mulL _ _ _ _ _ _ q158 q159 (@Cash.Proof.aj ℝ _ _ _)
     have q161 := Cash.L.posScaleD _ _ _ 2 q152 q160 (Cash.L.negD _ _ 1 q157 (Cash.L.packD _ _ q155))
     have q162 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q163 := Cash.Proof.both _ _ _ _ _ _ _ q15 q162 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q164 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q163 q161)
     have q165 := @Cash.Proof.hpos ℝ q5 (⟨128009095916544293, 0, 49999999⟩) rfl
     have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨128009095916544293, 0, 49999999⟩) (⟨0, 128009095916544293, 49999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q167 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨128009095916544293, 0, 49999999⟩) (⟨11080685281, 0, 2⟩) q32 rfl
     have q168 := Cash.Proof.mulL _ _ _ _ _ _ q166 q167 (@Cash.Proof.aj ℝ _ _ _)
     let q170 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ q50)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q6)
     have q171 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q11) rfl
     have q172 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q173 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q174 := Cash.L.assemble _ _ _ _ _ _ q27 q27 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q172 q173
     have q175 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q7
     have q176 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q177 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q57 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q57 q176 (@Cash.Proof.azl ℝ q5 q57)
     have q178 := Cash.Proof.both _ _ _ _ _ _ _ q177 q122 (@Cash.Proof.azr ℝ q5 q57)
     have q179 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q174 q9 q53 q171 q175 q178
     have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
     have q181 := @Cash.L.weaken ℝ _ q12 1 3 rfl (Cash.L.refute _ _ q70)
     have q182 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q180 q181
     have q183 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q184 := @Cash.Proof.cLeaf ℝ q5 q50 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q185 := Cash.Proof.both _ _ _ _ _ _ _ q156 q184 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q186 := Cash.Proof.both _ _ _ _ _ _ _ q185 q183 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q187 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
     have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q32 rfl
     have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q50) rfl
     have q190 := Cash.Proof.mulL _ _ _ _ _ _ q188 q189 (@Cash.Proof.aj ℝ _ _ q57)
     have q191 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q57) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
     have q193 := fun (q169 : Cash.L.D q170 3) => have q192 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q190 q187 q191) (Cash.L.negD _ _ _ q186 q169) :);
       (Cash.L.orClash _ _ _ _ q179 q182 q192 :)
     have q194 := @Cash.L.unpackD ℝ q5 q170 Cash.Proof.Kind.eq (Cash.L.refute _ _ q193)
     have q195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 2⟩) (⟨1, 0, 5⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
     have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) q32 rfl
     have q197 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 2⟩) (⟨0, 1, 5⟩) (@Cash.Proof.epsR ℝ q5 q50) rfl
     have q198 := Cash.Proof.mulL _ _ _ _ _ _ q196 q197 (@Cash.Proof.aj ℝ _ _ _)
     let q199 := Cash.Proof.leaf ⟨0, 1, 5⟩ q50
     have q200 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q199) q149
     have q201 := Cash.Proof.heqMul _ _ _ q194 (Cash.Proof.mulL _ _ _ _ _ _ q198 q195 q200)
     have q202 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨11080685281, 0, 2⟩) (⟨1, 0, 2⟩) (⟨11080685282, 0, 2⟩) rfl
     have q203 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨11080685282, 0, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q199
     let q204 := Cash.Proof.node (Cash.Proof.leaf ⟨11080685282, 0, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q199
     have q205 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q202 q203) (@Cash.Proof.aj ℝ q5 q204 q149)
     have q206 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 128009095916544293, 49999999⟩ Cash.Proof.eps) (Cash.Proof.node q204 q149)
     have q207 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q164 q165 q168) q201 (Cash.Proof.left1 _ _ _ _ _ q205 q206)
     have q208 := @Cash.Proof.ajs ℝ q5 q147 (Cash.Proof.leaf ⟨0, 128009095916544293, 49999999⟩ Cash.Proof.eps)
     have q209 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (⟨1, 0, 2⟩) rfl
     let q210 := Cash.Proof.node q148 q204
     let q211 := Cash.Proof.leaf ⟨1, 0, 2⟩ q6
     have q212 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q148 q204) q209 (@Cash.Proof.aj ℝ q5 q210 q211)
     have q213 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128009095916544293, 49999999⟩ Cash.Proof.eps) q147) (Cash.Proof.node q210 q211)
     have q214 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q151 q207 (Cash.Proof.both _ _ _ _ _ _ _ q208 q212 q213)
     let q216 := Cash.Proof.pre (Real.log q3) 1 Cash.Proof.eps
     let q217 := Cash.Proof.leaf ⟨0, 1, 0⟩ q216
     let q218 := Cash.Proof.node q123 q217
     have q219 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q127 (@Cash.L.topD ℝ q5 q129)
     have q220 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-(g + 1))))
     have q221 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) (@Cash.Proof.normMul ℝ _ _ _ _ _ q44 (@Cash.Proof.normMul ℝ _ _ _ _ q12 _ (@Cash.Proof.normNat ℝ _ 4) (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) q171)
       (@Cash.Proof.normAtom ℝ q5 (rexp (-t))) q55) q120
     let q222 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q223 := @Cash.Proof.cLeaf ℝ q5 q222 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q224 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q223
     let q225 := Cash.Proof.leaf ⟨0, 1, 0⟩ q222
     have q226 := Cash.Proof.normSub _ _ _ _ _ q221 q224 (@Cash.Proof.aj ℝ q5 q116 q225)
     have q228 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q115) rfl
     have q229 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q222) (@Eq.refl Bool true)
     let q230 := Cash.Proof.leaf ⟨0, 1, 3⟩ q222
     have q231 := Cash.Proof.mulL _ _ _ _ _ _ q228 q229 (@Cash.Proof.aj ℝ q5 q129 q230)
     have q233 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q222) rfl
     have q234 := @Cash.Proof.mulL ℝ _ q129 q230 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q116 q225 (Cash.Proof.node q116 q225) q127 q233 (@Cash.Proof.aj ℝ q5 q116 q225)
     have q236 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (Real.log q3))
     have q237 := @Cash.Proof.cLeaf ℝ q5 q222 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q238 := @Cash.Proof.left1 ℝ _ q116 q225 (Cash.Proof.leaf ⟨1, 0, 0⟩ q222) Cash.Proof.z q116 q237 (@Cash.Proof.azr ℝ q5 q116)
     have q239 := @Cash.Proof.cLeaf ℝ q5 q216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q240 := Cash.Proof.left1 _ _ _ _ _ q239 (@Cash.Proof.azr ℝ q5 q123)
     have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@Cash.Proof.epsR ℝ q5 q117) rfl
     have q245 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) (@Cash.Proof.epsR ℝ q5 q216) rfl
     have q246 := Cash.Proof.mulL _ _ _ _ _ _ q244 q245 (@Cash.Proof.aj ℝ _ _ _)
     have q248 := @Cash.Proof.cLeaf ℝ q5 q86 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
     have q249 := Cash.Proof.both _ _ _ _ _ _ _ q15 q248 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q250 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
     have q251 := @Cash.Proof.cLeaf ℝ q5 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q252 := Cash.Proof.both _ _ _ _ _ _ _ q250 q251 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q253 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
     have q254 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q253
     have q255 := @Cash.Proof.ajs ℝ q5 q87 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
     have q256 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) q254 q255
     have q257 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q256 hg
     have q258 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q259 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q5 q86) rfl
     have q260 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q86)
     have q261 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q258 q259 q260) (Cash.L.negD _ _ 5 q252 (Cash.L.packD _ _ q257))
     have q262 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q86)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q249 q261)
     have q263 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨112, 0, 2⟩) (⟨0, 112, 2⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q264 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨112, 0, 2⟩) (⟨7, 0, 5⟩) (@Cash.Proof.epsR ℝ q5 q86) rfl
     have q265 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 112, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨7, 0, 5⟩ q86)
     have q266 := Cash.Proof.hmul _ _ _ _ _ q262 (@Cash.Proof.hpos ℝ q5 (⟨112, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q263 q264 q265)
     have q267 := Cash.Proof.both _ _ _ _ _ _ _ q15 q251 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q268 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ g _ q87 _ _ (@Cash.Proof.normAtom ℝ q5 g) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ q87 _)) q267
     have q269 := @Cash.Proof.cLeaf ℝ q5 q216 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q270 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Real.log q3)) q269
     have q271 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q86) q217
     have q272 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q86) q217)
     have q273 := Cash.Proof.normSub _ _ _ _ _ q268 q270 (Cash.Proof.left1 _ _ _ _ _ q271 q272)
     have q274 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q273 (And.right (Cash.L.Rules.exp (-(g + 1))))
     have q275 := @Cash.Proof.cLeaf ℝ q5 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q276 := Cash.Proof.both _ _ _ _ _ _ _ q275 q239 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q277 := Cash.Proof.both _ _ _ _ _ _ _ q10 q276 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q278 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q87 (Cash.Proof.leaf ⟨1, 0, 0⟩ q216))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q277 (Cash.L.packD _ _ q274))
     have q279 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q280 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@Cash.Proof.epsR ℝ q5 q86) rfl
     have q281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@Cash.Proof.epsR ℝ q5 q216) rfl
     have q282 := Cash.Proof.mulL _ _ _ _ _ _ q280 q281 (@Cash.Proof.aj ℝ _ _ _)
     let q283 := Cash.Proof.leaf ⟨1, 0, 5⟩ q216
     have q284 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 5⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 5⟩ q86) q283)
     have q285 := Cash.Proof.heqMul _ _ _ q278 (Cash.Proof.mulL _ _ _ _ _ _ q279 q282 q284)
     have q286 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 112, 2⟩) (⟨1, 0, 5⟩) (⟨0, 223, 5⟩) rfl
     have q287 := @Cash.Proof.aLeaf ℝ q5 q86 (⟨7, 0, 5⟩) (⟨1, 0, 5⟩) (⟨4, 0, 2⟩) rfl
     let q288 := Cash.Proof.leaf ⟨4, 0, 2⟩ q86
     let q289 := Cash.Proof.node q288 q283
     have q290 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 5⟩ q86) q283 (Cash.Proof.leaf ⟨7, 0, 5⟩ q86) q288 q289 q287 (@Cash.Proof.aj ℝ q5 q288 q283)
     have q291 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 223, 5⟩ Cash.Proof.eps) q289
     have q292 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q266 q285 (Cash.Proof.both _ _ _ _ _ _ _ q286 q290 q291)
     have q293 := @Cash.Proof.cLeaf ℝ q5 q216 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
     have q294 := Cash.Proof.right1 _ _ _ _ _ q293 (@Cash.Proof.azr ℝ q5 q288)
     let q295 := Cash.Proof.leaf ⟨1, 0, 5⟩ q117
     have q296 := Cash.Proof.left1 _ _ _ _ _ q294 (@Cash.Proof.aj ℝ q5 q295 q288)
     have q297 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 223, 5⟩ Cash.Proof.eps) (Cash.Proof.node q295 q288)
     have q299 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 128009095916544293, 49999999⟩) (⟨0, 223, 5⟩) (⟨0, 384027293324632879, 149999999⟩) rfl
     have q300 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 384027293324632879, 149999999⟩ Cash.Proof.eps) q147
     let q301 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 384027293324632879, 149999999⟩ Cash.Proof.eps) q147
     have q302 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 128009095916544293, 49999999⟩ Cash.Proof.eps) q147 (Cash.Proof.leaf ⟨0, 223, 5⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 384027293324632879, 149999999⟩ Cash.Proof.eps) q301 q299 q300
     have q303 := @Cash.Proof.cLeaf ℝ q5 q117 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
     have q304 := @Cash.Proof.left0 ℝ _ q148 q204 q295 Cash.Proof.z q204 q303 (@Cash.Proof.azl ℝ q5 q204)
     let q305 := Cash.Proof.node q211 q288
     have q306 := Cash.Proof.both _ _ _ _ _ _ _ q304 (@Cash.Proof.aj ℝ q5 q211 q288) (@Cash.Proof.aj ℝ q5 q204 q305)
     have q307 := @Cash.Proof.aj ℝ q5 q301 (Cash.Proof.node q204 q305)
     have q309 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨384027293324632879, 0, 149999999⟩) (⟨0, 384027293324632879, 149999999⟩) rfl
     have q310 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
     have q311 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨384027293324632879, 0, 149999999⟩ Cash.Proof.eps) q81 (Cash.Proof.leaf ⟨0, 384027293324632879, 149999999⟩ Cash.Proof.eps) q147 Cash.Proof.z Cash.Proof.z Cash.Proof.z q309 q310
       (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q312 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 11080685282, 2⟩) (⟨11080685282, 0, 2⟩) rfl
     have q313 := @Cash.Proof.cLeaf ℝ q5 q50 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
     have q314 := Cash.Proof.both _ _ _ _ _ _ _ q312 q313 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q315 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨0, 4, 2⟩) (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) rfl
     have q316 := @Cash.Proof.cLeaf ℝ q5 q86 (⟨0, 4, 2⟩) (⟨4, 0, 2⟩) rfl
     have q317 := Cash.Proof.both _ _ _ _ _ _ _ q315 q316 (@Cash.Proof.azr ℝ _ _)
     have q318 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
     have q319 := Cash.Proof.both _ _ _ _ _ _ _ q311 (Cash.Proof.both _ _ _ _ _ _ _ q314 q317 q318) q318
     have q322 := fun (q1 : ¬Nat.cast L * (4 * Nat.cast L * rexp (-t)) ≤ q3) => have q227 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q226 (@Cash.Proof.negLE ℝ _ _ q3 q1) :); have q232 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5
       (⟨1, 0, 3⟩) rfl) q231 (Cash.L.packD _ _ q227) :); have q235 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q234 q232 :); have q242 := (fun (q215 : Cash.L.D q218 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q116) q236 q238 q240 _ 1 _ _ q219 (Cash.L.packD _ _ q220) q235 q215 (@Eq.refl Bool true) :); have q243 := (@Cash.L.unpackD ℝ q5 q218 Cash.Proof.Kind.gt (Cash.L.refute _ _ q242) :);
       have q247 := (Cash.Proof.hmul _ _ _ _ _ q243 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 5⟩) rfl) q246 :); have q298 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q247 q292 (Cash.Proof.right1 _ _ _ _ _ q296 q297) :);
       have q308 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q214 q298 (Cash.Proof.both _ _ _ _ _ _ _ q302 q306 q307) :); have q320 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q113 q308 q319 :);
       have q321 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q320 q137 :); (Cash.Proof.hfalse q321 :)
     exact Classical.byContradiction q322)

end Crown
end OAI.NumberTheory.RankCircuits.Sharp
