-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Track
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Tie

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real Stage Filter

variable {K : Type} [Field K] {R : Stage K}

namespace Stage

/-- Layer part of the test at 2. -/
structure Layers (R : Stage K) where
  port : ℕ → R.Port
  all n : (port n).All
  anti : Antitone port
  product a b : (port a).Product (port b) (port (a+b))
  twice n x : port n x → port (n+1) (x+x)
  strict n x : port n x → port (2*n+1) (x^2) → port (n+1) x

namespace Layers

/-- Level n on positive slices. -/
def Level (B : R.Layers) (n : ℕ) := (B.port n).On

namespace Level

variable {B : R.Layers} {m n : ℕ} {x y : R.A}

lemma lower (h : B.Level n x) (e : m ≤ n) : B.Level m x :=
  fun p => B.anti e (h p)

lemma add (h : B.Level n x) (g : B.Level n y) : B.Level n (x+y) := Port.On.add h g

lemma sub (h : B.Level n x) (g : B.Level n y) : B.Level n (x-y) := Port.On.sub h g

lemma sum {I : Type*} {x : I → R.A} {s : Finset I} (h : ∀ i ∈ s, B.Level n (x i)) :
    B.Level n (∑ i ∈ s, x i) :=
  Port.On.sum h

end Level
end Layers
end Stage

namespace Crown

/-- The properties of the pure crown (output at index 0). -/
structure Pure (L : ℕ) (p y : R.A) : Prop where
  quiet (h : R.Hue) : h.ink.On p → h.ink.On y
  level (B : R.Layers) (n : ℕ) : B.Level n p → B.Level (L*n) y
  next (B : R.Layers) (n : ℕ) : B.Level n p → B.Level (L*n+1) y → B.Level (n+1) p

variable {x p y : R.A} {L : ℕ} {d : Knife}

lemma Pure.refl (p : R.A) : Pure 1 p p :=
  ⟨fun _ => id,fun _ _ => by rw [one_mul]; exact id,
    fun _ _ _ => by rw [one_mul]; exact id⟩

lemma Pure.tie (g : Pure L p x) (hx : R.Pos x)
    (hd : d.t = 1/2) (h : d.Tied x x y) : Pure (2*L) p y where
  quiet c hp := h.ideal hd hx hx c.all c.ideal (g.quiet c hp)
  level B n hp := by
    rw [mul_assoc,two_mul]
    exact h.on hd hx hx (B.all _) (B.all _) (B.all _) (B.product _ _)
      (g.level B n hp) (g.level B n hp)
  next B n hp hy := by
    rw [mul_assoc] at hy
    exact g.next B n hp
      (Knife.diagonal hd (B.all (L*n)) (B.all (2*(L*n)))
        (by rw [two_mul]; exact B.product _ _)
        (B.twice _) (B.strict _) hx (g.level B n hp) h hy)

/-- Guarantees at a test, for a whole row of trees up to order L. -/
structure Row (L : ℕ) (η : ℝ) (x p : R.A) (out : ℕ → R.A) : Prop where
  pure : Pure L p (out 0)
  specialize (h : R.Hue) (a : K) (matchup : h.Like x (a • p)) (m : ℕ) (hm : m ≤ L) :
    h.Like (out m) (a^m • out 0)
  track (T : R.Track) (z ε : ℝ) :
    T.Window 1 z ε x → T.On 0 p → ∀ m, m ≤ L →
    T.Window m (z + log L) (ε-4*η*L) (out m)

lemma Row.single {η : ℝ} (hη : 0 ≤ η) {u : ℕ → R.A} (hp : u 0 = p) (hx : u 1 = x) :
    Row 1 η x p u := by
  subst p; subst x
  refine ⟨.refl _,?_,?_⟩
  · rintro c a cmp (_|_|m) hm
    · rw [pow_zero,one_smul]; exact .refl _
    · rw [pow_one]; exact cmp
    · omega
  · rintro T z ε hx hp (_|_|m) hm
    · exact hp.window
    · rw [Nat.cast_one,log_one,add_zero]
      exact hx.shrink (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                           let q5 := Cash.Proof.pre η 1 Cash.Proof.eps
                           have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                           have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 η) q4 q6
                           have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 hη
                           have q9 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
                           have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 η) q9
                           have q11 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                           have q12 := Cash.Proof.normMul _ _ _ _ _ q10 (@Cash.Proof.normOne ℝ q3) q11
                           have q13 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                           have q14 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ q5)
                           have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) (Cash.Proof.normNeg _ _ _ q12 q13) q14
                           have q16 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q16
                           have q18 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 4, 0⟩ q5)
                           have q19 := Cash.Proof.normSub _ _ _ _ _ q15 q17 (Cash.Proof.left1 _ _ _ _ _ q16 q18)
                           have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                           have q23 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q25 := fun (q1 : ¬ε - 4 * η * 1 ≤ ε) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (@Cash.Proof.negLE ℝ _ _ ε q1) :); have q22 := (Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q3
                             (⟨1, 0, 3⟩) rfl) q21 :); have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q22 q23 :); (Cash.Proof.hfalse q24 :)
                           exact Classical.byContradiction q25))
    · omega

set_option maxHeartbeats 4000000 in
lemma log_near (hd : d.t = 1/2) (small : d.eta ≤ 1/8)
    {r a : ℝ} (hr : 0 < r) (h : d.Near r a) :
    |log a + log 2 - log r| ≤ 4*d.eta := by
  have ha := h.pos hr
  rcases h with ⟨l,u⟩
  unfold Knife.lo at l; unfold Knife.hi at u
  rw [hd] at l u
  have up : (a*2)/r ≤ 1+4*d.eta := by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                       let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       let q6 := Cash.Proof.pre r 1 Cash.Proof.eps
                                       have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 r) q7
                                       let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                       have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q8 (@Cash.Proof.azl ℝ q5 q9)
                                       have q12 := fun (q4 : r = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q4
                                       let q14 := Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps
                                       have q15 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
                                       have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                       have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r) (@Cash.Proof.normAtom ℝ q5 (r⁻¹)) q16
                                       let q18 := Cash.Proof.pre r 1 q14
                                       have q19 := @Cash.Proof.cLeaf ℝ q5 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q17 q19) (@Cash.Proof.aj ℝ _ _ _)
                                       have q22 := fun (q13 : r * r⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q20 q13
                                       have q23 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 r))
                                       have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                       let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                       have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r) q25 (@Cash.Proof.azr ℝ q5 q26)
                                       have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 hr
                                       have q29 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q31 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.eq q9) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q24 q28 q29)
                                       have q32 := Or.resolve_left (Or.imp q12 q22 (And.right (And.right q23))) q31
                                       let q33 := Cash.Proof.pre d.eta 1 Cash.Proof.eps
                                       have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q33) rfl
                                       have q35 := Cash.Proof.preR d.eta _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q18)
                                       have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
                                       let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
                                       let q38 := Cash.Proof.pre d.eta 1 q18
                                       have q39 := @Cash.Proof.ajs ℝ q5 q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
                                       have q40 := Cash.Proof.heqMul _ _ _ q32 (Cash.Proof.mulL _ _ _ _ _ _ q34 q36 q39)
                                       have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d.eta) q25 (@Cash.Proof.azr ℝ q5 q37)
                                       have q42 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 (Knife.pos d)
                                       have q43 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                       have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q43 rfl
                                       have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normNat ℝ q5 2) q44
                                       have q46 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
                                       have q47 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q46 rfl
                                       have q48 := Cash.Proof.normMul _ _ _ _ _ q45 (@Cash.Proof.normAtom ℝ q5 (r⁻¹)) q47
                                       have q49 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (a * 2) r) q48
                                       have q50 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q51 := @Cash.Proof.cLeaf ℝ q5 q33 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                       have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                       have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normMul ℝ _ _ _ _ q37 _ (@Cash.Proof.normNat ℝ _ 4) (@Cash.Proof.normAtom ℝ q5 d.eta)
                                         (@Cash.Proof.mLeaf ℝ _ _ q33 q33 _ _ _ (@Cash.Proof.epsL ℝ q5 q33) rfl)) (@Cash.Proof.aj ℝ _ _ _)) q52
                                       have q54 := Cash.Proof.normSub _ _ _ _ _ q49 q53 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                       have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q33) rfl
                                       have q57 := Cash.Proof.preB d.eta _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                       have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) q57 rfl
                                       let q59 := Cash.Proof.pre a 1 q14
                                       have q60 := Cash.Proof.preL d.eta _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q59)
                                       have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q60 rfl
                                       let q62 := Cash.Proof.pre d.eta 1 q59
                                       let q63 := Cash.Proof.pre d.eta 2 Cash.Proof.eps
                                       have q64 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q62) (Cash.Proof.leaf ⟨0, 4, 0⟩ q63)
                                       have q65 := Cash.Proof.mulR _ _ _ _ _ _ q56 (Cash.Proof.mulR _ _ _ _ _ _ q61 q58 q64) (@Cash.Proof.ajs ℝ _ _ _)
                                       have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q5 q33) rfl
                                       have q67 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q62) (@Eq.refl Bool true)
                                       have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                       let q69 := Cash.Proof.leaf ⟨8, 0, 0⟩ q62
                                       let q70 := Cash.Proof.leaf ⟨0, 16, 0⟩ q63
                                       have q71 := Cash.Proof.mulL _ _ _ _ _ _ q67 q68 (@Cash.Proof.aj ℝ q5 q69 q70)
                                       let q72 := Cash.Proof.leaf ⟨0, 4, 0⟩ q33
                                       have q73 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q69 q70) q72
                                       have q75 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                       have q76 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q75
                                       have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                       have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q76 q77
                                       have q79 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q37
                                       have q80 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q78) (@Cash.Proof.normAtom ℝ q5 d.eta) q79
                                       have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
                                       have q82 := Cash.Proof.preL d.eta _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
                                       have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
                                       have q84 := Cash.Proof.mulL _ _ _ _ _ _ q81 q83 (@Cash.Proof.aj ℝ _ _ _)
                                       have q85 := Cash.Proof.normMul _ _ _ _ _ q80 (@Cash.Proof.normAtom ℝ q5 r) q84
                                       have q86 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q86
                                       have q88 := Cash.Proof.normSub _ _ _ _ _ q85 q87 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                       have q89 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q88 u
                                       have q90 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre d.eta 1 q6)
                                       have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q90 rfl
                                       have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                       have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q43 rfl
                                       have q94 := @Cash.Proof.aj ℝ q5 q26 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                       have q95 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q26 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre d.eta 1 q6))
                                       have q96 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q92 q93 q94) q91 q95
                                       have q97 := Cash.Proof.hmul _ _ _ _ _ q89 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q96
                                       have q99 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                       have q100 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
                                       have q101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (r⁻¹)) q99 q100
                                       have q103 := fun (q98 : 0 < r⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q101 q98
                                       have q106 := fun (q104 : r ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 q104
                                       have q109 := fun (q107 : Cash.Proof.Holds Cash.Proof.Kind.ge q9) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q107 q28 q29)
                                       have q110 := Or.resolve_right (Or.imp q103 q106 (And.left q23)) q109
                                       have q111 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL d.eta _ _ _ 1 q15) rfl
                                       have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q46 rfl
                                       have q113 := Cash.Proof.mulL _ _ _ _ _ _ q16 q112 (@Cash.Proof.ajs ℝ _ _ _)
                                       have q114 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q59) (Cash.Proof.leaf ⟨1, 0, 0⟩ q18)) (Cash.Proof.leaf ⟨2, 0, 0⟩ q38)
                                       have q115 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q97 q110 (Cash.Proof.mulL _ _ _ _ _ _ q113 q111 q114)
                                       have q116 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q38) (@Eq.refl Bool true)
                                       have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q59) rfl
                                       have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q18) rfl
                                       have q119 := Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@Cash.Proof.aj ℝ _ _ _)
                                       let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
                                       let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                                       let q122 := Cash.Proof.leaf ⟨1, 0, 1⟩ q18
                                       have q123 := @Cash.Proof.aj ℝ q5 q120 (Cash.Proof.node q121 q122)
                                       have q124 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q115 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q116 q119 q123)
                                       have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                       have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                       have q127 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q42 q42 q125) (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) q126
                                       have q128 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q124 q127 (@Cash.Proof.left0 ℝ _ q120 _ _ _ _ (@Cash.Proof.aj ℝ _ q120 _) (@Cash.Proof.aj ℝ _ _ _))
                                       have q129 := @Cash.Proof.aLeaf ℝ q5 q63 (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                       let q130 := Cash.Proof.leaf ⟨0, 8, 0⟩ q63
                                       let q131 := Cash.Proof.leaf ⟨8, 0, 0⟩ q63
                                       let q132 := Cash.Proof.node q120 q130
                                       have q133 := @Cash.Proof.right1 ℝ _ q120 q131 q70 q130 q132 q129 (@Cash.Proof.aj ℝ q5 q120 q130)
                                       have q134 := Cash.Proof.left1 _ _ _ _ _ q133 (@Cash.Proof.aj ℝ q5 q69 q132)
                                       let q135 := Cash.Proof.node q122 q72
                                       have q136 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q72 q122) (@Cash.Proof.aj ℝ q5 q121 q135)
                                       let q137 := Cash.Proof.node q69 q132
                                       let q138 := Cash.Proof.node q121 q135
                                       have q139 := Cash.Proof.both _ _ _ _ _ _ _ q134 q136 (@Cash.Proof.aj ℝ q5 q137 q138)
                                       have q141 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                       have q142 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                       have q143 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 8) q142
                                       have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                       have q145 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q143 q144
                                       have q146 := @Cash.Proof.cLeaf ℝ q5 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q147 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 d.eta) q146
                                       let q148 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
                                       have q149 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 7⟩ Cash.Proof.eps) q148
                                       have q150 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 8) q145) q147 q149
                                       have q151 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q150 small
                                       have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                       have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q5 q33) rfl
                                       have q154 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 8, 0⟩ q33)
                                       have q155 := Cash.Proof.hmul _ _ _ _ _ q151 (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q152 q153 q154)
                                       have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                       have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q59) rfl
                                       have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q5 q33) rfl
                                       have q159 := Cash.Proof.mulR _ _ _ _ _ _ q157 q158 (@Cash.Proof.aj ℝ _ _ q72)
                                       let q160 := Cash.Proof.leaf ⟨2, 0, 0⟩ q59
                                       have q161 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q160 q72)
                                       have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q33) rfl
                                       have q163 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨2, 0, 0⟩) (⟨0, 16, 0⟩) q60 rfl
                                       have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨0, 4, 0⟩) (⟨32, 0, 0⟩) q57 rfl
                                       let q165 := Cash.Proof.leaf ⟨0, 16, 0⟩ q62
                                       let q166 := Cash.Proof.leaf ⟨32, 0, 0⟩ q63
                                       have q167 := Cash.Proof.mulR _ _ _ _ _ _ q163 q164 (@Cash.Proof.aj ℝ q5 q165 q166)
                                       have q168 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨8, 0, 0⟩ q33) (Cash.Proof.node q165 q166)
                                       have q169 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q165
                                       let q170 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q165
                                       have q171 := Cash.Proof.right0 _ _ _ _ _ q169 (@Cash.Proof.aj ℝ q5 q170 q166)
                                       have q172 := @Cash.Proof.aLeaf ℝ q5 q33 (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                       let q173 := Cash.Proof.leaf ⟨4, 0, 0⟩ q33
                                       let q174 := Cash.Proof.node q160 q173
                                       have q175 := @Cash.Proof.left1 ℝ _ q160 q72 (Cash.Proof.leaf ⟨8, 0, 0⟩ q33) q173 q174 q172 (@Cash.Proof.aj ℝ q5 q160 q173)
                                       have q176 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q170 q166) q174
                                       have q177 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q156 q159 q161) (Cash.Proof.mulR _ _ _ _ _ _ q162 q167 q168) (Cash.Proof.both _ _ _ _ _ _ _ q171 q175 q176)
                                       have q179 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 1⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                       have q180 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                       have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 16, 0⟩) (⟨1, 0, 1⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q5 q62) rfl
                                       let q182 := Cash.Proof.leaf ⟨0, 8, 0⟩ q62
                                       have q183 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q182
                                       let q184 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q182
                                       let q185 := Cash.Proof.leaf ⟨16, 0, 0⟩ q63
                                       have q186 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q180 q181 q183) q179 (@Cash.Proof.aj ℝ q5 q184 q185)
                                       have q187 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q59) rfl
                                       have q188 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q33) rfl
                                       have q189 := Cash.Proof.mulL _ _ _ _ _ _ q187 q188 (@Cash.Proof.aj ℝ _ _ _)
                                       let q190 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                                       have q191 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q184 q185) (Cash.Proof.node q190 (Cash.Proof.leaf ⟨2, 0, 0⟩ q33))
                                       have q193 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q18) rfl
                                       have q194 := Cash.Proof.mulL _ _ _ _ _ _ q77 q193 (@Cash.Proof.aj ℝ _ _ _)
                                       have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) q57 rfl
                                       have q196 := Cash.Proof.mulL _ _ _ _ _ _ q34 q195 (@Cash.Proof.ajs ℝ q5 q37 q130)
                                       have q197 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q155 q42 q196
                                       have q198 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q130
                                       let q199 := Cash.Proof.leaf ⟨0, 1, 1⟩ q18
                                       have q200 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q130) (Cash.Proof.node q199 q37)
                                       have q201 := Cash.Proof.both _ _ _ _ _ _ _ q198 (@Cash.Proof.aj ℝ q5 q199 q37) q200
                                       have q202 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q32 q194) q197 q201
                                       have q203 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                       have q204 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q182 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) Cash.Proof.z q182 q203 (@Cash.Proof.azl ℝ q5 q182)
                                       have q205 := @Cash.Proof.aLeaf ℝ q5 q63 (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                       let q206 := Cash.Proof.node q182 q131
                                       have q207 := @Cash.Proof.both ℝ _ q184 q185 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q130 q182 q131 q206 q204 q205 (@Cash.Proof.aj ℝ q5 q182 q131)
                                       have q208 := @Cash.Proof.aLeaf ℝ q5 q33 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                       let q209 := Cash.Proof.leaf ⟨3, 0, 0⟩ q33
                                       let q210 := Cash.Proof.node q199 q209
                                       have q211 := @Cash.Proof.right1 ℝ _ q199 q37 (Cash.Proof.leaf ⟨2, 0, 0⟩ q33) q209 q210 q208 (@Cash.Proof.aj ℝ q5 q199 q209)
                                       have q212 := Cash.Proof.left1 _ _ _ _ _ q211 (@Cash.Proof.aj ℝ q5 q190 q210)
                                       let q213 := Cash.Proof.node q190 q210
                                       have q214 := Cash.Proof.both _ _ _ _ _ _ _ q207 q212 (@Cash.Proof.aj ℝ q5 q206 q213)
                                       have q216 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                       have q217 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                       have q218 := @Cash.Proof.left1 ℝ _ q120 q130 q131 Cash.Proof.z q120 q217 (@Cash.Proof.azr ℝ q5 q120)
                                       have q219 := @Cash.Proof.both ℝ _ q69 q132 q182 q131 Cash.Proof.z q120 q120 q216 q218 (@Cash.Proof.azl ℝ q5 q120)
                                       have q220 := @Cash.Proof.cLeaf ℝ q5 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q221 := @Cash.Proof.cLeaf ℝ q5 q18 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                       have q222 := @Cash.Proof.aLeaf ℝ q5 q33 (⟨0, 4, 0⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q223 := Cash.Proof.both _ _ _ _ _ _ _ q221 q222 (@Cash.Proof.azl ℝ q5 q148)
                                       have q224 := @Cash.Proof.both ℝ _ q121 q135 q190 q210 Cash.Proof.z q148 q148 q220 q223 (@Cash.Proof.azl ℝ q5 q148)
                                       have q225 := @Cash.Proof.both ℝ _ q137 q138 q206 q213 q120 q148 (Cash.Proof.node q120 q148) q219 q224 (@Cash.Proof.aj ℝ q5 q120 q148)
                                       have q228 := fun (q1 : ¬a * 2 / r ≤ 1 + 4 * d.eta) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                         have q74 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q42 q55 q65) (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q71 q66 q73) :);
                                         have q140 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q74 q128 q139 :); have q178 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q155 q55 q177 :);
                                         have q192 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q178 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q186 q189 q191) :);
                                         have q215 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q192 q202 q214 :); have q226 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q140 q215 q225 :);
                                         have q227 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q226 (@Cash.Proof.both ℝ _ _ q37 q120 q148 _ _ _ (@Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true)) q146
                                         (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q227 :)
                                       exact Classical.byContradiction q228)
  have low : r/(a*2) ≤ 1+4*d.eta := by
    have : r ≤ 4*a := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          let q4 := Cash.Proof.pre a 1 Cash.Proof.eps
                          have q5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
                          have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 a) q5
                          have q7 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                          let q8 := Cash.Proof.pre r 1 Cash.Proof.eps
                          let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                          have q10 := @Cash.Proof.aj ℝ q3 q9 (Cash.Proof.leaf ⟨0, 4, 0⟩ q4)
                          have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) (Cash.Proof.normNeg _ _ _ q6 q7) q10
                          have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q8) rfl
                          have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                          let q15 := Cash.Proof.leaf ⟨0, 8, 0⟩ q4
                          have q16 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ q8) q15
                          have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q19 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                          have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q18 q19
                          have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 ha
                          have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                          have q23 := Cash.Proof.hmul _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q3 (⟨6, 0, 0⟩) rfl) q22
                          have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q25 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q26 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q25
                          have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q26 q27
                          let q29 := Cash.Proof.pre d.eta 1 Cash.Proof.eps
                          have q30 := @Cash.Proof.cLeaf ℝ q3 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 d.eta) q30
                          have q32 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
                          have q33 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q28) q31 q32
                          have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 q8) rfl
                          have q35 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q29)
                          have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
                          have q37 := Cash.Proof.mulL _ _ _ _ _ _ q34 q36 (@Cash.Proof.aj ℝ _ _ _)
                          have q38 := Cash.Proof.normMul _ _ _ _ _ q33 (@Cash.Proof.normAtom ℝ q3 r) q37
                          have q39 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                          let q40 := Cash.Proof.pre r 1 q29
                          have q41 := @Cash.Proof.cLeaf ℝ q3 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q42 := Cash.Proof.both _ _ _ _ _ _ _ q39 q41 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) (Cash.Proof.normNeg _ _ _ q38 q42) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                          have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 l
                          have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q8) rfl
                          have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q40) rfl
                          have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                          have q48 := Cash.Proof.mulL _ _ _ _ _ _ q46 q47 (@Cash.Proof.aj ℝ _ _ _)
                          let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                          let q50 := Cash.Proof.leaf ⟨2, 0, 0⟩ q40
                          have q51 := @Cash.Proof.aj ℝ q3 q49 (Cash.Proof.node q50 (Cash.Proof.leaf ⟨2, 0, 0⟩ q4))
                          have q52 := Cash.Proof.hmul _ _ _ _ _ q44 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q45 q48 q51)
                          have q53 := @Cash.Proof.aLeaf ℝ q3 q4 (⟨6, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) rfl
                          let q54 := Cash.Proof.leaf ⟨8, 0, 0⟩ q4
                          let q55 := Cash.Proof.node q50 q54
                          have q56 := @Cash.Proof.right1 ℝ _ q50 (Cash.Proof.leaf ⟨2, 0, 0⟩ q4) (Cash.Proof.leaf ⟨6, 0, 0⟩ q4) q54 q55 q53 (@Cash.Proof.aj ℝ q3 q50 q54)
                          have q57 := Cash.Proof.right1 _ _ _ _ _ q56 (@Cash.Proof.aj ℝ q3 q49 q55)
                          have q58 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q23 q52 q57
                          have q59 := @Cash.Proof.aLeaf ℝ q3 q8 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q60 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                          have q61 := @Cash.Proof.right1 ℝ _ q50 q54 q15 Cash.Proof.z q50 q60 (@Cash.Proof.azr ℝ q3 q50)
                          have q62 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ q8) q15 q49 q55 q9 q50 (Cash.Proof.node q9 q50) q59 q61 (@Cash.Proof.aj ℝ q3 q9 q50)
                          have q64 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                          have q65 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q66 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 8) q65
                          have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q66 q67
                          have q69 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
                          have q70 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 8) q68) q31 q69
                          have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q70 small
                          have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q3 q29) rfl
                          have q74 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 8, 0⟩ q29)
                          have q75 := Cash.Proof.hmul _ _ _ _ _ q71 (@Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q72 q73 q74)
                          have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q8) rfl
                          have q77 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q29)
                          have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) q77 rfl
                          have q79 := Cash.Proof.mulR _ _ _ _ _ _ q76 q78 (@Cash.Proof.aj ℝ _ q9 _)
                          have q80 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q40) rfl
                          have q81 := Cash.Proof.preB d.eta _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                          have q82 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 16, 0⟩) (Cash.Proof.preL r _ _ _ 1 q81) rfl
                          have q83 := Cash.Proof.mulR _ _ _ _ _ _ q80 q82 (@Cash.Proof.ajs ℝ _ q50 _)
                          have q84 := @Cash.Proof.aLeaf ℝ q3 q40 (⟨0, 8, 0⟩) (⟨2, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                          let q85 := Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre r 1 (Cash.Proof.pre d.eta 2 Cash.Proof.eps))
                          have q86 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q85 q9) (Cash.Proof.leaf ⟨0, 6, 0⟩ q40)
                          have q87 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q9 q85) q84 q86
                          have q90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q91 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps))
                          have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (r⁻¹)) q90 q91
                          have q94 := fun (q89 : 0 < r⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q92 q89
                          have q96 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q96
                          have q98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q97 (@Cash.Proof.azl ℝ q3 q49)
                          have q100 := fun (q95 : r ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q98 q95
                          have q101 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 r))
                          have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q18 (@Cash.Proof.azr ℝ q3 q9)
                          have q104 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q103 hr
                          have q105 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q107 := fun (q102 : Cash.Proof.Holds Cash.Proof.Kind.ge q49) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q102 q104 q105)
                          have q108 := Or.resolve_right (Or.imp q94 q100 (And.left q101)) q107
                          have q109 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps)
                          have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q109) rfl
                          let q111 := Cash.Proof.pre a 1 (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps)
                          have q112 := @Cash.Proof.cLeaf ℝ q3 q111 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q113 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ r) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normMul ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a)
                            (@Cash.Proof.normNat ℝ q3 2) q47) (@Cash.Proof.normAtom ℝ q3 (r⁻¹)) (@Cash.Proof.mLeaf ℝ _ q4 _ _ _ _ _ (Cash.Proof.preL a _ _ _ 1 q109) rfl))) q112
                          have q114 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q29) rfl
                          have q115 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 d.eta) q114
                          let q116 := Cash.Proof.leaf ⟨4, 0, 0⟩ q29
                          have q117 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q116
                          have q118 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q115 q117
                          let q119 := Cash.Proof.leaf ⟨0, 2, 0⟩ q111
                          have q120 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q119 q116)
                          have q121 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q116 q119) q120
                          have q122 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q118 q113 q121) up
                          have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q111) rfl
                          have q124 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q29) rfl
                          have q125 := Cash.Proof.mulL _ _ _ _ _ _ q123 q124 (@Cash.Proof.aj ℝ _ _ _)
                          have q126 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q111) (Cash.Proof.leaf ⟨2, 0, 0⟩ q29))
                          have q127 := Cash.Proof.hmul _ _ _ _ _ q122 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q27 q125 q126)
                          have q128 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q21 q108 q110) q127 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                            (@Cash.Proof.cLeaf ℝ _ q111 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                          have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q3 q29) rfl
                          have q131 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ q29)
                          have q132 := Cash.Proof.hmul _ _ _ _ _ q71 (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q129 q130 q131)
                          have q133 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                          have q134 := @Cash.Proof.aLeaf ℝ q3 q29 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q135 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q29)
                          have q136 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q132 q128 (Cash.Proof.both _ _ _ _ _ _ _ q133 q134 q135)
                          have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q8) rfl
                          have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q35 rfl
                          have q139 := Cash.Proof.mulL _ _ _ _ _ _ q137 q138 (@Cash.Proof.aj ℝ _ q9 _)
                          have q140 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q136 q104 q139
                          have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q40) rfl
                          have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q81) rfl
                          have q143 := Cash.Proof.mulR _ _ _ _ _ _ q141 q142 (@Cash.Proof.ajs ℝ _ _ _)
                          have q144 := @Cash.Proof.aLeaf ℝ q3 q40 (⟨0, 8, 0⟩) (⟨0, 2, 0⟩) (⟨0, 10, 0⟩) rfl
                          let q145 := Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre r 1 (Cash.Proof.pre d.eta 2 Cash.Proof.eps))
                          let q146 := Cash.Proof.leaf ⟨0, 10, 0⟩ q40
                          have q147 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q145 q9) q146
                          have q148 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q9 q145) q144 q147
                          have q149 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q140 q75 (Cash.Proof.mulL _ _ _ _ _ _ q79 q143 q148)
                          have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q8) rfl
                          have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨6, 0, 0⟩) (⟨0, 24, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                          let q152 := Cash.Proof.leaf ⟨0, 24, 0⟩ q4
                          have q153 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨6, 0, 0⟩ q8) q152
                          have q155 := @Cash.Proof.aLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨7, 0, 0⟩) rfl
                          let q156 := Cash.Proof.leaf ⟨7, 0, 0⟩ q8
                          let q157 := Cash.Proof.node q145 q156
                          have q158 := @Cash.Proof.left1 ℝ _ q145 q9 (Cash.Proof.leaf ⟨6, 0, 0⟩ q8) q156 q157 q155 (@Cash.Proof.aj ℝ q3 q145 q156)
                          have q159 := @Cash.Proof.aj ℝ q3 q157 (Cash.Proof.node q146 q152)
                          have q160 := Cash.Proof.both _ _ _ _ _ _ _ q158 (@Cash.Proof.aj ℝ q3 q146 q152) q159
                          have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                          have q163 := Cash.Proof.hmul _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl) q162
                          have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q3 q8) rfl
                          have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q40) rfl
                          have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                          have q167 := Cash.Proof.mulL _ _ _ _ _ _ q165 q166 (@Cash.Proof.aj ℝ _ _ _)
                          let q168 := Cash.Proof.leaf ⟨0, 8, 0⟩ q8
                          let q169 := Cash.Proof.leaf ⟨16, 0, 0⟩ q40
                          have q170 := @Cash.Proof.aj ℝ q3 q168 (Cash.Proof.node q169 (Cash.Proof.leaf ⟨16, 0, 0⟩ q4))
                          have q171 := Cash.Proof.hmul _ _ _ _ _ q44 (@Cash.Proof.hpos ℝ q3 (⟨16, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q164 q167 q170)
                          have q172 := @Cash.Proof.aLeaf ℝ q3 q4 (⟨8, 0, 0⟩) (⟨16, 0, 0⟩) (⟨24, 0, 0⟩) rfl
                          let q173 := Cash.Proof.leaf ⟨24, 0, 0⟩ q4
                          let q174 := Cash.Proof.node q169 q173
                          have q175 := @Cash.Proof.right1 ℝ _ q169 (Cash.Proof.leaf ⟨16, 0, 0⟩ q4) q54 q173 q174 q172 (@Cash.Proof.aj ℝ q3 q169 q173)
                          have q176 := Cash.Proof.right1 _ _ _ _ _ q175 (@Cash.Proof.aj ℝ q3 q168 q174)
                          have q177 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q163 q171 q176
                          have q178 := @Cash.Proof.aLeaf ℝ q3 q8 (⟨7, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 1, 0⟩) rfl
                          let q179 := Cash.Proof.node q145 q49
                          have q180 := @Cash.Proof.left1 ℝ _ q145 q156 q168 q49 q179 q178 (@Cash.Proof.aj ℝ q3 q145 q49)
                          have q181 := @Cash.Proof.aLeaf ℝ q3 q40 (⟨0, 10, 0⟩) (⟨16, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                          have q182 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 24, 0⟩) (⟨24, 0, 0⟩) rfl
                          have q183 := Cash.Proof.both _ _ _ _ _ _ _ q181 q182 (@Cash.Proof.azr ℝ _ _)
                          have q184 := @Cash.Proof.aj ℝ q3 q179 (Cash.Proof.leaf ⟨6, 0, 0⟩ q40)
                          have q187 := fun (q1 : ¬r ≤ 4 * a) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ q1) :); have q17 := (Cash.Proof.hmul _ _ _ _ _ q12 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl)
                            (Cash.Proof.mulL _ _ _ _ _ _ q13 q14 q16) :); have q63 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q17 q58 q62 :);
                            have q88 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q63 q75 (Cash.Proof.mulL _ _ _ _ _ _ q79 q83 q87) :); have q154 := (Cash.Proof.hmul _ _ _ _ _ q12 (@Cash.Proof.hpos ℝ q3 (⟨6, 0, 0⟩) rfl)
                            (Cash.Proof.mulL _ _ _ _ _ _ q150 q151 q153) :); have q161 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q149 q154 q160 :);
                            have q185 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q161 q177 (Cash.Proof.both _ _ _ _ _ _ _ q180 q183 q184) :);
                            have q186 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q88 q185 (@Cash.Proof.both ℝ _ _ _ q179 _ _ _ _ (@Cash.Proof.both ℝ _ q85 q9 q145 q49 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q96
                            (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q40 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q186 :)
                          exact Classical.byContradiction q187)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := a * 2
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q6 := q3⁻¹
     let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
     have q8 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r) (@Cash.Proof.normAtom ℝ q5 q6) q9
     let q11 := Cash.Proof.pre d.eta 1 Cash.Proof.eps
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q11) rfl
     have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 d.eta) q12
     let q14 := Cash.Proof.leaf ⟨4, 0, 0⟩ q11
     have q15 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14
     have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q13 q15
     have q17 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q18 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q20 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 r q3) q10) (Cash.Proof.normNeg _ _ _ q16 q19) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q24 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 8) q23
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q24 q25
     have q27 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 d.eta) q27
     have q29 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
     have q30 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 8) q26) q28 q29
     have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 small
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
     have q34 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 8, 0⟩ q11)
     have q35 := Cash.Proof.hmul _ _ _ _ _ q31 (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q32 q33 q34)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q5 q11) rfl
     let q38 := Cash.Proof.pre r 1 q7
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q38) (@Eq.refl Bool true)
     let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
     have q41 := @Cash.Proof.aj ℝ q5 q40 (Cash.Proof.leaf ⟨0, 4, 0⟩ q11)
     have q42 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q40 (Cash.Proof.leaf ⟨0, 4, 0⟩ q11))
     have q43 := Cash.Proof.mulR _ _ _ _ _ _ q36 (Cash.Proof.mulR _ _ _ _ _ _ q39 q37 q41) q42
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
     have q45 := Cash.Proof.preB d.eta _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨0, 4, 0⟩) (⟨32, 0, 0⟩) q45 rfl
     have q47 := Cash.Proof.preL d.eta _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q38)
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) q47 (@Eq.refl Bool true)
     let q49 := Cash.Proof.pre d.eta 1 q38
     let q50 := Cash.Proof.leaf ⟨0, 8, 0⟩ q49
     let q51 := Cash.Proof.pre d.eta 2 Cash.Proof.eps
     let q52 := Cash.Proof.leaf ⟨32, 0, 0⟩ q51
     have q53 := Cash.Proof.mulR _ _ _ _ _ _ q48 q46 (@Cash.Proof.aj ℝ q5 q50 q52)
     have q54 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨8, 0, 0⟩ q11) (Cash.Proof.node q50 q52)
     have q55 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q50
     let q56 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q50
     have q57 := Cash.Proof.right0 _ _ _ _ _ q55 (@Cash.Proof.aj ℝ q5 q56 q52)
     have q58 := @Cash.Proof.aLeaf ℝ q5 q11 (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have q59 := @Cash.Proof.left1 ℝ _ q40 (Cash.Proof.leaf ⟨0, 4, 0⟩ q11) (Cash.Proof.leaf ⟨8, 0, 0⟩ q11) q14 (Cash.Proof.node q40 q14) q58 (@Cash.Proof.aj ℝ q5 q40 q14)
     have q60 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q56 q52) (Cash.Proof.node q40 q14)
     have q61 := Cash.Proof.mulL _ _ _ _ _ _ q43 (Cash.Proof.mulR _ _ _ _ _ _ q44 q53 q54) (Cash.Proof.both _ _ _ _ _ _ _ q57 q59 q60)
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 2⟩) (⟨32, 0, 2⟩) (@Cash.Proof.epsR ℝ q5 q51) rfl
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 2⟩) (⟨0, 8, 2⟩) (@Cash.Proof.epsR ℝ q5 q49) (@Eq.refl Bool true)
     let q66 := Cash.Proof.leaf ⟨0, 8, 2⟩ q49
     have q67 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 2⟩ Cash.Proof.eps) q66
     let q68 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 2⟩ Cash.Proof.eps) q66
     let q69 := Cash.Proof.leaf ⟨32, 0, 2⟩ q51
     have q70 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q64 q65 q67) q63 (@Cash.Proof.aj ℝ q5 q68 q69)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q5 q38) (@Eq.refl Bool true)
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 2⟩) (⟨4, 0, 2⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
     let q73 := Cash.Proof.leaf ⟨1, 0, 2⟩ q38
     let q74 := Cash.Proof.leaf ⟨4, 0, 2⟩ q11
     have q75 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ q5 q73 q74)
     have q76 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q68 q69) (Cash.Proof.node q73 q74)
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q79 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q78
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q81 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q79 q80
     have q82 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
     have q83 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q81) q28 q82
     have q84 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre r 1 Cash.Proof.eps)
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q84 rfl
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL d.eta _ _ _ 1 q84) rfl
     have q87 := Cash.Proof.mulL _ _ _ _ _ _ q85 q86 (@Cash.Proof.aj ℝ _ _ _)
     have q88 := Cash.Proof.normMul _ _ _ _ _ q83 (@Cash.Proof.normAtom ℝ q5 r) q87
     have q89 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q90 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre d.eta 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q91 := Cash.Proof.both _ _ _ _ _ _ _ q89 q90 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (Cash.Proof.normNeg _ _ _ q88 q91) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q93 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q92 l
     have q96 := fun (q94 : 0 < q6) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
       (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q94
     let q98 := Cash.Proof.pre a 1 Cash.Proof.eps
     have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q98) rfl
     have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normNat ℝ q5 2) q99
     have q101 := @Cash.Proof.cLeaf ℝ q5 q98 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     let q102 := Cash.Proof.leaf ⟨0, 2, 0⟩ q98
     have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q100 q101) (@Cash.Proof.azl ℝ q5 q102)
     have q105 := fun (q97 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q103 q97
     have q106 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
     have q108 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q109 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q98)
     have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q108 q109
     have q111 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q110 ha
     have q112 := Cash.Proof.hmul _ _ _ _ _ q111 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q99
     have q113 := @Cash.Proof.cLeaf ℝ q5 q98 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q115 := fun (q107 : Cash.Proof.Holds Cash.Proof.Kind.ge q102) => have q114 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q107 q112 q113 :); (Cash.Proof.hfalse q114 :)
     have q116 := Or.resolve_right (Or.imp q96 q105 (And.left q106)) q115
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d.eta _ _ _ 1 q8) (@Eq.refl Bool true)
     have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q8 rfl
     have q119 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
     have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
     let q121 := Cash.Proof.pre a 1 q7
     let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ q121
     let q123 := Cash.Proof.leaf ⟨0, 1, 1⟩ q38
     have q124 := Cash.Proof.mulL _ _ _ _ _ _ q120 q118 (@Cash.Proof.ajs ℝ q5 q122 q123)
     have q125 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q123 q122) (Cash.Proof.leaf ⟨1, 0, 0⟩ q49)
     have q126 := Cash.Proof.hmul _ _ _ _ _ q93 q116 (Cash.Proof.mulL _ _ _ _ _ _ q124 q117 q125)
     have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 2⟩) (⟨8, 0, 2⟩) (@Cash.Proof.epsR ℝ q5 q49) rfl
     have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 2⟩) (⟨0, 4, 2⟩) (@Cash.Proof.epsR ℝ q5 q38) rfl
     have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 2⟩) (⟨8, 0, 2⟩) (@Cash.Proof.epsR ℝ q5 q121) (@Eq.refl Bool true)
     let q130 := Cash.Proof.leaf ⟨0, 4, 2⟩ q38
     let q131 := Cash.Proof.leaf ⟨8, 0, 2⟩ q121
     have q132 := Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@Cash.Proof.aj ℝ q5 q130 q131)
     have q133 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨8, 0, 2⟩ q49) (Cash.Proof.node q130 q131)
     have q134 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q126 (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q127 q132 q133)
     have q135 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 2⟩ Cash.Proof.eps) q69
     have q136 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨0, 8, 2⟩) (⟨8, 0, 2⟩) rfl
     have q137 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 2⟩ Cash.Proof.eps)
     have q138 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 2⟩ Cash.Proof.eps) q66 (Cash.Proof.leaf ⟨8, 0, 2⟩ q49) Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 2⟩ Cash.Proof.eps) q136 q137
     have q139 := @Cash.Proof.aLeaf ℝ q5 q38 (⟨1, 0, 2⟩) (⟨0, 4, 2⟩) (⟨0, 1, 0⟩) rfl
     let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
     let q141 := Cash.Proof.node q131 q74
     have q142 := Cash.Proof.both _ _ _ _ _ _ _ q139 (@Cash.Proof.ajs ℝ q5 q74 q131) (@Cash.Proof.aj ℝ q5 q140 q141)
     let q143 := Cash.Proof.node q140 q141
     have q144 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 2⟩ Cash.Proof.eps) q69) q143
     have q145 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q138 q135) q142 q144
     have q147 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
     have q148 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d.eta) q108 q147
     have q149 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q148 (Knife.pos d)
     have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
     have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 2⟩) (⟨32, 0, 2⟩) (@Cash.Proof.epsR ℝ q5 q51) rfl
     have q152 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q149 q149 q150) (@Cash.Proof.hpos ℝ q5 (⟨32, 0, 2⟩) rfl) q151
     have q153 := @Cash.Proof.aLeaf ℝ q5 q51 (⟨32, 0, 2⟩) (⟨32, 0, 2⟩) (⟨64, 0, 2⟩) rfl
     have q154 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨64, 0, 2⟩ q51)
     have q155 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨64, 0, 2⟩ q51)) q143
     have q156 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q153 q154) q155
     have q160 := fun (q158 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q103 q158
     have q162 := @Cash.Proof.cLeaf ℝ q5 q121 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q163 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q119 rfl
     have q164 := @Cash.Proof.normMul ℝ _ q3 q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q98) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨2, 0, 0⟩ q121) q100 (@Cash.Proof.normAtom ℝ q5 q6) q163
     have q165 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q121)
     have q166 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q164 q162) q165
     have q168 := fun (q161 : q3 * q6 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q166 q161
     have q171 := fun (q169 : Cash.Proof.Holds Cash.Proof.Kind.eq q102) => have q170 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q169 q112 q113 :); (Cash.Proof.hfalse q170 :)
     have q172 := Or.resolve_left (Or.imp q160 q168 (And.right (And.right q106))) q171
     have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 2⟩) (⟨4, 0, 2⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 2⟩) (⟨0, 8, 2⟩) (@Cash.Proof.epsR ℝ q5 q121) rfl
     have q175 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨4, 0, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 8, 2⟩ q121)
     have q176 := Cash.Proof.heqMul _ _ _ q172 (Cash.Proof.mulL _ _ _ _ _ _ q173 q174 q175)
     have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q11) rfl
     have q178 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) q45 rfl
     have q179 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 8, 0⟩ q51)
     have q180 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q35 q149 (Cash.Proof.mulL _ _ _ _ _ _ q177 q178 q179)
     have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨8, 0, 2⟩) (⟨0, 64, 2⟩) (@Cash.Proof.epsR ℝ q5 q51) rfl
     have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 2⟩) (⟨8, 0, 2⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
     have q183 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 64, 2⟩ q51) (Cash.Proof.leaf ⟨8, 0, 2⟩ q11)
     have q184 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q180 (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q181 q182 q183)
     have q185 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q176 q184 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q186 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 2⟩) (⟨4, 0, 2⟩) (⟨1, 0, 0⟩) rfl
     have q187 := @Cash.Proof.cLeaf ℝ q5 q51 (⟨64, 0, 2⟩) (⟨0, 64, 2⟩) rfl
     have q188 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q189 := @Cash.Proof.cLeaf ℝ q5 q121 (⟨8, 0, 2⟩) (⟨0, 8, 2⟩) rfl
     have q190 := @Cash.Proof.aLeaf ℝ q5 q11 (⟨4, 0, 2⟩) (⟨8, 0, 2⟩) (⟨4, 0, 0⟩) rfl
     have q191 := @Cash.Proof.both ℝ _ q131 q74 (Cash.Proof.leaf ⟨0, 8, 2⟩ q121) (Cash.Proof.leaf ⟨8, 0, 2⟩ q11) Cash.Proof.z q14 q14 q189 q190 (@Cash.Proof.azl ℝ q5 q14)
     have q192 := Cash.Proof.left1 _ _ _ _ _ q191 (@Cash.Proof.aj ℝ q5 q140 q14)
     have q193 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q140 q14)
     have q194 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q186 q187 q188) q192 q193
     have q197 := fun (q1 : ¬r / q3 ≤ 1 + 4 * d.eta) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q62 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q35 q21 q61 :);
       have q77 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q62 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q70 q75 q76) :);
       have q146 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q77 q134 q145 :); have q157 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q146 q152 q156 :);
       have q195 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q157 q185 q194 :); have q196 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q195 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
       (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q40 _ q140 q14 _ _ _ (@Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
       (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q196 :)
     exact Classical.byContradiction q197)
  have h1 := log_le_sub_one_of_pos (by positivity : 0 < a*2/r)
  have h2 := log_le_sub_one_of_pos (by positivity : 0 < r/(a*2))
  rw [log_div (by positivity) (by positivity),log_mul ha.ne' (by norm_num)] at h1 h2
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := log a + log 2 - log r
   let q4 := |q3|
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q8 := |q3|
   let q9 := Cash.Proof.pre (log r) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log r)) q10
   have q12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (log a)) (@Cash.Proof.normAtom ℝ q7 (log 2)) (@Cash.Proof.ajs ℝ _ _ _)
   have q13 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
   let q14 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
   let q15 := Cash.Proof.pre (log a) 1 Cash.Proof.eps
   have q16 := @Cash.Proof.aj ℝ q7 q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
   have q17 := Cash.Proof.normSub _ _ _ _ _ q12 q11 (Cash.Proof.left0 _ _ _ _ _ q13 q16)
   let q18 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q19 := @Cash.Proof.cLeaf ℝ q7 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q19
   let q21 := Cash.Proof.node q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
   let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   have q23 := Cash.Proof.normSub _ _ _ _ _ q17 q20 (@Cash.Proof.ajs ℝ q7 q21 q22)
   have q25 := fun (q6 : q8 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q6
   have q27 := @Cash.Proof.cLeaf ℝ q7 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q31 := Cash.Proof.both _ _ _ _ _ _ _ q30 q27 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q17 q31) q20 (@Cash.Proof.ajs ℝ _ _ q22)
   have q34 := fun (q26 : q8 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q26
   have q35 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q3))
   have q37 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre d.eta 1 Cash.Proof.eps)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q37 rfl
   have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) (@Cash.Proof.normAtom ℝ q7 d.eta) q38
   have q40 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre d.eta 1 Cash.Proof.eps))
   have q41 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) q39 q40
   let q42 := a * 2
   have q43 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q43 rfl
   have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 a) (@Cash.Proof.normNat ℝ q7 2) q44
   have q46 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q46) rfl
   have q48 := Cash.Proof.normMul _ _ _ _ _ q45 (@Cash.Proof.normAtom ℝ q7 (r⁻¹)) q47
   have q49 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre a 1 (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q50 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q42 r) q48) q49
   have q51 := Cash.Proof.normSub _ _ _ _ _ q41 q50 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q51 up
   have q53 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre d.eta 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) (Cash.Proof.normNeg _ _ _ q39 q53) (@Cash.Proof.aj ℝ _ _ _)
   have q56 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q56
   have q58 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q42 r) q48) q57 (@Cash.Proof.ajs ℝ _ _ _)
   let q59 := Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps))
   let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   let q61 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   let q62 := Cash.Proof.node q59 q60
   have q63 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q59 q60) (@Cash.Proof.aj ℝ q7 q61 q62)
   have q64 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q61 q62)
   have q65 := Cash.Proof.normSub _ _ _ _ _ q58 (Cash.Proof.normNeg _ _ _ q17 q31) (Cash.Proof.left1 _ _ _ _ _ q63 q64)
   have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 h1
   have q67 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q22
   have q68 := @Cash.Proof.cLeaf ℝ q7 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q69 := @Cash.Proof.left1 ℝ _ q59 q60 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) Cash.Proof.z q59 q68 (@Cash.Proof.azr ℝ q7 q59)
   have q70 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q71 := Cash.Proof.both _ _ _ _ _ _ _ q70 q10 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q72 := Cash.Proof.both _ _ _ _ _ _ _ q71 q69 (@Cash.Proof.azl ℝ q7 q59)
   let q73 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q22
   have q74 := Cash.Proof.both _ _ _ _ _ _ _ q67 q72 (@Cash.Proof.aj ℝ q7 q73 q59)
   have q79 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q42⁻¹ 1 Cash.Proof.eps)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q79) rfl
   have q81 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 r) (@Cash.Proof.normAtom ℝ q7 (q42⁻¹)) q80
   let q82 := Cash.Proof.pre r 1 (Cash.Proof.pre q42⁻¹ 1 Cash.Proof.eps)
   have q83 := @Cash.Proof.cLeaf ℝ q7 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 r q42) q81) q83
   have q85 := Cash.Proof.normSub _ _ _ _ _ q41 q84 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q85 low
   have q87 := Cash.Proof.both _ _ _ _ _ _ _ q71 q68 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (log r)) (@Cash.Proof.normNeg ℝ _ _ _ _ q12 (@Cash.Proof.both ℝ _ _ _ _ q60 _ _ _ q28 q27 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)))
     (@Cash.Proof.right0 ℝ _ _ q60 _ q61 _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q61 q60))) q87
   have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 r q42) q81) q57 (@Cash.Proof.ajs ℝ _ _ _)) q88 (@Cash.Proof.left1 ℝ _ _ _ q21 _ _ (@Cash.Proof.right0 ℝ _ q14 _ _ _ _
     (@Cash.Proof.aj ℝ _ _ q14) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q90 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q89 h2
   let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
   have q92 := Cash.Proof.left1 _ _ _ _ _ q30 (@Cash.Proof.azr ℝ q7 q91)
   have q93 := Cash.Proof.both _ _ _ _ _ _ _ q92 q27 (@Cash.Proof.azr ℝ q7 q91)
   have q94 := Cash.Proof.both _ _ _ _ _ _ _ q67 q93 (@Cash.Proof.aj ℝ q7 q73 q91)
   have q98 := fun (q1 : ¬q4 ≤ 4 * d.eta) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (Cash.Proof.negLE _ _ _ q1) :); have q77 := (fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q22 q21)) =>
     have q75 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q55 (Cash.Proof.hadd _ _ _ _ _ q66 q36 q74) (@Cash.Proof.both ℝ _ _ _ q73 q59 _ _ _ (@Cash.Proof.right1 ℝ _ _ q22 _ _ _ q19 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.ajs ℝ _ _ q59)
     (@Cash.Proof.aj ℝ _ _ _)) :); have q76 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q52 q75 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q56 (@Cash.Proof.both ℝ _ _ _ q59 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q53
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q76 :) :); have q97 := (fun (q78 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q22 (Cash.Proof.node q61 q60))) =>
     have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q55 (Cash.Proof.hadd _ _ _ _ _ q90 q78 q94) (@Cash.Proof.both ℝ _ _ _ q73 q91 _ _ _ (@Cash.Proof.right1 ℝ _ _ q22 _ _ _ q19 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.ajs ℝ _ _ q91)
     (@Cash.Proof.aj ℝ _ _ _)) :); have q96 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q86 q95 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q56 (@Cash.Proof.both ℝ _ _ _ q91 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q82 _ _ rfl) q53
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q96 :) :); (Or.elim (Or.imp q25 q34 (And.right q35)) q77 q97 :)
   exact Classical.byContradiction q98)

set_option maxHeartbeats 4000000 in
lemma Row.double {u v : ℕ → R.A} (hu : Row L d.eta x p u) (hL : 1 ≤ L)
    (fwd : ∀ m, R.Pos (u m)) (hd : d.t = 1/2) (small : d.eta ≤ 1/8)
    (hv : ∀ m, m ≤ 2*L → ∃ i j, i ≤ L ∧ j ≤ L ∧ i+j=m ∧ d.Tied (u i) (u j) (v m)) :
    Row (2*L) d.eta x p v := by
  have tied0 : d.Tied (u 0) (u 0) (v 0) := by
    obtain ⟨i,j,_,_,e,g⟩ := hv 0 (Nat.zero_le _)
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp e
    exact g
  refine ⟨hu.pure.tie (fwd _) hd tied0,?_,?_⟩
  · intro h a cmp m hm
    obtain ⟨i,j,hi,hj,rfl,g⟩ := hv m hm
    rw [pow_add]
    exact g.congr (tied0.scale _ _) hd (fwd _) (fwd _)
      (ge_scalar (fwd 0) _) (ge_scalar (fwd 0) _) h.all h.ideal
      (hu.specialize h a cmp i hi) (hu.specialize h a cmp j hj)
  · intro T z ε hx hp m hm o ho
    obtain ⟨i,j,hi,hj,rfl,g⟩ := hv m hm
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at ho
    have hu' := hu.track T z ε hx hp
    have closer (s) (hs : d.Near o.r s) :
        |log s - (z + log L)| ≤ ε-4*d.eta*L := by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 := log s - (z + log (Nat.cast L))
       let q3 := |q2|
       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       let q7 := Cash.Proof.pre d.eta 1 Cash.Proof.eps
       let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
       have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d.eta) q6 (@Cash.Proof.azr ℝ q5 q8)
       have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Knife.pos d)
       have q11 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 L hL
       have q12 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 1) q12
       have q14 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) q13 q14
       have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
       have q17 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)
       have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d.eta _ _ _ 1 q17) rfl
       have q19 := Cash.Proof.mulR _ _ _ _ _ _ q16 q18 (@Cash.Proof.ajs ℝ _ _ _)
       have q20 := Cash.Proof.hmul _ _ _ _ _ q10 (Cash.Proof.certify _ _ _ _ q15 q11) q19
       have q21 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
       have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 d.eta) q21
       have q23 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL d.eta _ _ _ 1 q17) rfl
       have q24 := Cash.Proof.normMul _ _ _ _ _ q22 (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) q23
       let q25 := Cash.Proof.pre d.eta 1 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)
       have q26 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
       have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) (Cash.Proof.normNeg _ _ _ q24 q26) (@Cash.Proof.ajs ℝ _ _ _)
       have q28 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
       let q29 := Cash.Proof.pre ε 1 Cash.Proof.eps
       have q30 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q31 := Cash.Proof.both _ _ _ _ _ _ _ q28 q30 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       let q32 := Cash.Proof.pre q3 1 Cash.Proof.eps
       let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
       let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
       let q35 := Cash.Proof.node q34 q33
       have q36 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ q25) q35
       have q37 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q33 q34) q36
       have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (Cash.Proof.normNeg _ _ _ q27 q31) q37
       have q40 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
       have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q29) rfl
       have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q32) (@Eq.refl Bool true)
       let q43 := Cash.Proof.leaf ⟨0, 1, 3⟩ q29
       let q44 := Cash.Proof.leaf ⟨1, 0, 3⟩ q32
       have q45 := Cash.Proof.mulL _ _ _ _ _ _ q41 q42 (@Cash.Proof.aj ℝ q5 q43 q44)
       let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
       have q47 := @Cash.Proof.aj ℝ q5 q46 (Cash.Proof.node q43 q44)
       have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q50 := log s + log 2 - log o.r
       let q51 := |q50|
       let q52 := Cash.Proof.pre q51 1 Cash.Proof.eps
       have q53 := @Cash.Proof.cLeaf ℝ q5 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q51) q53
       let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
       have q56 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ q7) q55
       have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q22 q54 q56) (log_near hd small (@Point.pos K qi1 R o) hs)
       have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q52) (@Eq.refl Bool true)
       have q59 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
       let q60 := Cash.Proof.leaf ⟨0, 1, 3⟩ q52
       have q61 := Cash.Proof.mulL _ _ _ _ _ _ q58 q59 (@Cash.Proof.aj ℝ q5 q60 q8)
       have q62 := Cash.Proof.hmul _ _ _ _ _ q57 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q61
       have q64 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log 2)) (@Cash.Proof.normAtom ℝ q5 (log (Nat.cast L))) (@Cash.Proof.aj ℝ _ _ _)
       let q65 := Cash.Proof.pre z 1 Cash.Proof.eps
       let q66 := Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps
       have q67 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨1, 0, 0⟩ q66)
       let q68 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨1, 0, 0⟩ q66)
       have q69 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) q68
       have q70 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 z) q64 (Cash.Proof.right1 _ _ _ _ _ q67 q69)
       have q71 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q72 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q73 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q74 := Cash.Proof.both _ _ _ _ _ _ _ q72 q73 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q75 := Cash.Proof.both _ _ _ _ _ _ _ q71 q74 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log o.r)) (Cash.Proof.normNeg _ _ _ q70 q75) (@Cash.Proof.aj ℝ _ _ _)
       let q77 := Cash.Proof.pre (log o.r) 1 Cash.Proof.eps
       have q78 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q79 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q80 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q81 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q82 := Cash.Proof.both _ _ _ _ _ _ _ q80 q81 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q83 := Cash.Proof.both _ _ _ _ _ _ _ q79 q82 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q84 := Cash.Proof.both _ _ _ _ _ _ _ q78 q83 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q85 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q86 := Cash.Proof.both _ _ _ _ _ _ _ q85 q75 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q87 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q76 q84) q86
       let q88 := log o.r - (z + (log 2 + log (Nat.cast L)))
       let q89 := |q88|
       let q90 := Cash.Proof.pre q89 1 Cash.Proof.eps
       let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
       let q92 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q65) (Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
       let q93 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) q92
       have q94 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q77) (Cash.Proof.node q93 q91)
       have q95 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q91 q93) q94
       have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q89) q87 q95
       let q97 := |q88|
       let q98 := -q88
       have q99 := @And.right (0 ≤ q97) (q88 ≤ q97 ∧ q98 ≤ q97 ∧ (q97 = q88 ∨ q97 = q98)) (@Cash.Rules.abs_rule ℝ q5 q88)
       have q100 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q96 (And.left (And.right q99))
       have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q77) rfl
       have q102 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
       have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q102 rfl
       have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q65) rfl
       have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q66) rfl
       have q106 := Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@Cash.Proof.aj ℝ _ _ _)
       let q107 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 3⟩ q65) (Cash.Proof.leaf ⟨0, 1, 3⟩ q66)
       have q108 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) q107
       have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q90) (@Eq.refl Bool true)
       let q110 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) q107
       let q111 := Cash.Proof.leaf ⟨1, 0, 3⟩ q90
       have q112 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q103 q106 q108) q109 (@Cash.Proof.aj ℝ q5 q110 q111)
       have q113 := Cash.Proof.mulL _ _ _ _ _ _ q101 q112 (@Cash.Proof.aj ℝ _ _ _)
       have q114 := Cash.Proof.hmul _ _ _ _ _ q100 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q113
       let q115 := Cash.Proof.node q46 q60
       have q116 := @Cash.Proof.ajs ℝ q5 q115 (Cash.Proof.leaf ⟨1, 0, 3⟩ q77)
       let q117 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 3⟩ q77) q115
       have q118 := Cash.Proof.left0 _ _ _ _ _ q116 (@Cash.Proof.aj ℝ q5 q117 q8)
       let q119 := Cash.Proof.node q44 q111
       have q120 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q44 q111) (@Cash.Proof.aj ℝ q5 q43 q119)
       let q121 := Cash.Proof.node q43 q119
       have q122 := Cash.Proof.right1 _ _ _ _ _ q120 (@Cash.Proof.aj ℝ q5 q110 q121)
       have q123 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q117 q8) (Cash.Proof.node q110 q121)
       have q126 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ z _ _ _ q68 (@Cash.Proof.normAtom ℝ q5 z) (@Cash.Proof.normAtom ℝ q5 (log (Nat.cast L))) q67) q74
       let q127 := Cash.Proof.pre (log s) 1 Cash.Proof.eps
       let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ q127
       have q129 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log s)) q126 (@Cash.Proof.ajs ℝ q5 q128 q92)
       have q130 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
       have q132 := @Cash.Proof.normNeg ℝ _ q3 q33 q131 (@Cash.Proof.normAtom ℝ q5 q3) q130
       let q133 := Cash.Proof.node q128 q131
       have q134 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q128 q131) (@Cash.Proof.aj ℝ q5 q92 q133)
       have q136 := fun (q125 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q129 q132 q134) q125
       have q138 := @Cash.Proof.cLeaf ℝ q5 q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q139 := Cash.Proof.both _ _ _ _ _ _ _ q82 q138 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q127
       have q141 := @Cash.Proof.normNeg ℝ _ q2 (Cash.Proof.node q92 q128) (Cash.Proof.node q68 q140) q129 q139
       have q142 := @Cash.Proof.aj ℝ q5 q68 (Cash.Proof.node q140 q131)
       have q143 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q140 q131) q142
       have q145 := fun (q137 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q141 q132 q143) q137
       have q146 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q2))
       have q149 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
       have q150 := @Cash.Proof.aLeaf ℝ q5 q25 (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
       let q151 := Cash.Proof.leaf ⟨8, 0, 0⟩ q25
       have q152 := Cash.Proof.left0 _ _ _ _ _ q150 (@Cash.Proof.aj ℝ q5 q151 q55)
       let q153 := Cash.Proof.node q151 q55
       have q154 := Cash.Proof.both _ _ _ _ _ _ _ q152 q149 (@Cash.Proof.azr ℝ q5 q153)
       have q155 := Cash.Proof.left0 _ _ _ _ _ q154 (@Cash.Proof.aj ℝ q5 q153 q35)
       have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
       have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
       have q158 := Cash.Proof.mulL _ _ _ _ _ _ q156 q157 (@Cash.Proof.aj ℝ _ _ _)
       have q159 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q20 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q158
       have q161 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q89 q88 q91 _ _ (@Cash.Proof.normAtom ℝ q5 q89) (Cash.Proof.normNeg _ _ _ q76 q84) (@Cash.Proof.right1 ℝ _ _ _ q91 _ _ (@Cash.Proof.ajs ℝ _ q91 _)
         (@Cash.Proof.aj ℝ _ _ _))) (And.left q99)
       have q162 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q128 _ _ (@Cash.Proof.normAtom ℝ q5 (log s)) (@Cash.Proof.normAtom ℝ q5 (log 2)) (@Cash.Proof.ajs ℝ _ q128 _))
         (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log o.r)) q78) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q85 (@Cash.Proof.both ℝ _ _ q128 _ q140 _ _ _ q71 q138 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
         (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
       have q163 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q51) q162 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       let q164 := |q50|
       let q165 := -q50
       have q166 := @And.right (0 ≤ q164) (q50 ≤ q164 ∧ q165 ≤ q164 ∧ (q164 = q50 ∨ q164 = q165)) (@Cash.Rules.abs_rule ℝ q5 q50)
       have q167 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q163 (And.left q166)
       have q168 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q17 rfl
       have q169 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) q168
       have q170 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (Cash.Proof.preL d.eta _ _ _ 1 q17) rfl
       have q171 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
       let q172 := Cash.Proof.leaf ⟨0, 8, 0⟩ q25
       have q173 := @Cash.Proof.normNeg ℝ _ (4 * d.eta * (2 * Nat.cast L)) q151 q172 (Cash.Proof.normMul _ _ _ _ _ q22 q169 q170) q171
       let q174 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
       have q175 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q173 (@Cash.Proof.ajs ℝ q5 q174 q172)
       have q176 := @Cash.Proof.cLeaf ℝ q5 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q177 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
       have q178 := @Cash.Proof.normNeg ℝ _ q89 q91 q177 (@Cash.Proof.normAtom ℝ q5 q89) q176
       have q179 := @Cash.Proof.aj ℝ q5 q172 (Cash.Proof.node q174 q177)
       have q180 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q174 q177) q179
       have q181 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q175 q178 q180) ho
       have q182 := Cash.Proof.hadd _ _ _ _ _ q167 q181 (@Cash.Proof.both ℝ _ _ _ q172 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q172 _ _ (@Cash.Proof.ajs ℝ _ _ q172) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left1 ℝ _ _ q140 _ _ _
         (@Cash.Proof.aj ℝ _ q140 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
       have q183 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) q68 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) Cash.Proof.z q68 q71 (@Cash.Proof.azl ℝ q5 q68)
       have q184 := Cash.Proof.right1 _ _ _ _ _ q176 (@Cash.Proof.azr ℝ q5 q174)
       have q185 := Cash.Proof.right1 _ _ _ _ _ q184 (@Cash.Proof.aj ℝ q5 q140 q174)
       let q186 := Cash.Proof.node q140 q174
       have q187 := Cash.Proof.both _ _ _ _ _ _ _ q183 q185 (@Cash.Proof.aj ℝ q5 q68 q186)
       let q188 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
       let q189 := Cash.Proof.node q172 q188
       have q190 := Cash.Proof.right0 _ _ _ _ _ q85 (@Cash.Proof.azl ℝ q5 q189)
       have q191 := @Cash.Proof.aj ℝ q5 q189 (Cash.Proof.node q68 q186)
       have q192 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q161 q182 (Cash.Proof.both _ _ _ _ _ _ _ q190 q187 q191)
       have q193 := @Cash.Proof.cLeaf ℝ q5 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q194 := @Cash.Proof.both ℝ _ q151 q55 q172 q188 Cash.Proof.z Cash.Proof.z Cash.Proof.z q171 q193 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q195 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q196 := @Cash.Proof.left0 ℝ _ q34 q33 q174 Cash.Proof.z q33 q195 (@Cash.Proof.azl ℝ q5 q33)
       let q197 := Cash.Proof.node q140 q33
       have q198 := @Cash.Proof.right1 ℝ _ q140 q174 q35 q33 q197 q196 (@Cash.Proof.aj ℝ q5 q140 q33)
       have q199 := Cash.Proof.right1 _ _ _ _ _ q198 (@Cash.Proof.aj ℝ q5 q68 q197)
       have q200 := Cash.Proof.both _ _ _ _ _ _ _ q194 q199 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q68 q197))
       have q202 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q203 := Cash.Proof.both _ _ _ _ _ _ _ q138 q202 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q204 := Cash.Proof.both _ _ _ _ _ _ _ q82 q203 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q65) rfl
       have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q66) rfl
       have q210 := Cash.Proof.mulL _ _ _ _ _ _ q208 q209 (@Cash.Proof.aj ℝ _ _ _)
       have q211 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q127) rfl
       have q212 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q32) rfl
       let q213 := Cash.Proof.leaf ⟨0, 1, 3⟩ q32
       have q214 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 3⟩ q127) q213
       let q215 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 3⟩ q65) (Cash.Proof.leaf ⟨1, 0, 3⟩ q66)
       have q216 := @Cash.Proof.aj ℝ q5 q215 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 3⟩ q127) q213)
       have q217 := Cash.Proof.mulL _ _ _ _ _ _ q210 (Cash.Proof.mulL _ _ _ _ _ _ q211 q212 q214) q216
       have q218 := @Cash.Proof.cLeaf ℝ q5 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q219 := Cash.Proof.both _ _ _ _ _ _ _ q79 q218 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q220 := Cash.Proof.both _ _ _ _ _ _ _ q78 q219 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q221 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q51) (Cash.Proof.normNeg _ _ _ q162 q220) (@Cash.Proof.right0 ℝ _ _ _ q188 _ _ (@Cash.Proof.ajs ℝ _ q188 _) (@Cash.Proof.aj ℝ _ _ _))
       have q222 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q221 (And.left (And.right q166))
       have q223 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q77) rfl
       have q224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q52) rfl
       let q225 := Cash.Proof.leaf ⟨0, 1, 3⟩ q77
       let q226 := Cash.Proof.leaf ⟨1, 0, 3⟩ q52
       have q227 := Cash.Proof.mulL _ _ _ _ _ _ q223 q224 (@Cash.Proof.aj ℝ q5 q225 q226)
       have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q102 rfl
       have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q127) rfl
       have q230 := Cash.Proof.mulL _ _ _ _ _ _ q228 q229 (@Cash.Proof.aj ℝ _ _ _)
       have q231 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q225 q226) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 3⟩ q127))
       have q232 := Cash.Proof.hmul _ _ _ _ _ q222 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q227 q230 q231)
       have q233 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 3⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
       have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q29) rfl
       have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q90) rfl
       let q236 := Cash.Proof.leaf ⟨1, 0, 3⟩ q29
       let q237 := Cash.Proof.leaf ⟨0, 1, 3⟩ q90
       have q238 := Cash.Proof.mulL _ _ _ _ _ _ q234 q235 (@Cash.Proof.aj ℝ q5 q236 q237)
       let q239 := Cash.Proof.leaf ⟨0, 2, 0⟩ q25
       have q240 := @Cash.Proof.aj ℝ q5 q239 (Cash.Proof.node q236 q237)
       have q241 := Cash.Proof.hmul _ _ _ _ _ q181 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q233 q238 q240)
       have q242 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q232 q241 (@Cash.Proof.both ℝ _ _ _ q239 _ _ _ _ (@Cash.Proof.left1 ℝ _ q225 q226 q239 _ _ (@Cash.Proof.ajs ℝ _ q226 q239) (@Cash.Proof.aj ℝ _ q225 _))
         (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
       have q243 := @Cash.Proof.ajs ℝ q5 q215 (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
       have q244 := @Cash.Proof.cLeaf ℝ q5 q127 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
       let q245 := Cash.Proof.node q213 q237
       have q246 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q213 q237) (@Cash.Proof.aj ℝ q5 q236 q245)
       let q247 := Cash.Proof.node q236 q245
       have q248 := Cash.Proof.both _ _ _ _ _ _ _ q244 q246 (@Cash.Proof.azl ℝ q5 q247)
       let q249 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) q215
       have q250 := Cash.Proof.both _ _ _ _ _ _ _ q243 q248 (@Cash.Proof.aj ℝ q5 q249 q247)
       have q251 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q225 (Cash.Proof.node q239 q226)) (Cash.Proof.node q249 q247)
       have q253 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
       have q254 := @Cash.Proof.aLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
       have q255 := @Cash.Proof.cLeaf ℝ q5 q52 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
       let q256 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
       have q257 := Cash.Proof.both _ _ _ _ _ _ _ q254 q255 (@Cash.Proof.azr ℝ q5 q256)
       have q258 := Cash.Proof.both _ _ _ _ _ _ _ q253 q257 (@Cash.Proof.azl ℝ q5 q256)
       have q259 := Cash.Proof.left0 _ _ _ _ _ q258 (@Cash.Proof.aj ℝ q5 q256 q8)
       have q260 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
       have q261 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
       have q262 := @Cash.Proof.cLeaf ℝ q5 q90 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
       have q263 := @Cash.Proof.both ℝ _ q44 q111 q213 q237 Cash.Proof.z Cash.Proof.z Cash.Proof.z q261 q262 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q264 := @Cash.Proof.both ℝ _ q43 q119 q236 q245 Cash.Proof.z Cash.Proof.z Cash.Proof.z q260 q263 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q265 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
       have q266 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
       have q267 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
       have q268 := Cash.Proof.both _ _ _ _ _ _ _ q266 q267 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q269 := Cash.Proof.both _ _ _ _ _ _ _ q265 q268 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q270 := Cash.Proof.both _ _ _ _ _ _ _ q269 q264 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q271 := Cash.Proof.both _ _ _ _ _ _ _ q259 q270 (@Cash.Proof.azr ℝ _ _)
       have q273 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q274 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q275 := Cash.Proof.both _ _ _ _ _ _ _ q273 q274 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q277 := fun (q1 : ¬q3 ≤ ε - 4 * d.eta * Nat.cast L) => have q39 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q38 (@Cash.Proof.negLE ℝ _ q3 _ q1) :); have q48 := (Cash.Proof.hmul _ _ _ _ _ q39 (@Cash.Proof.hpos ℝ q5
         (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q40 q45 q47) :); have q63 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q48 q62 (@Cash.Proof.left0 ℝ _ q46 _ _ _ _ (@Cash.Proof.right0 ℝ _ q60 q8 q46 _ _
         (@Cash.Proof.aj ℝ _ q46 q60) (@Cash.Proof.aj ℝ _ _ q8)) (@Cash.Proof.aj ℝ _ _ _)) :); have q124 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q63 q114 (Cash.Proof.both _ _ _ _ _ _ _ q118 q122 q123) :);
         have q148 := (Cash.Proof.hadd _ _ _ _ _ q39 q57 (@Cash.Proof.left0 ℝ _ _ q35 _ _ _ (@Cash.Proof.right0 ℝ _ q55 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q55) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q35)) :);
         have q160 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q148 q159 q155 :); have q201 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q160 q192 q200 :); have q206 := (fun
         (q147 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q92 q133)) => have q205 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q147 q201 q204 :); (Cash.Proof.hfalse q205 :) :); have q207 := (Or.resolve_left (Or.imp q136 q145
         (And.right q146)) q206 :); have q252 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q207 q217) q242 (Cash.Proof.right1 _ _ _ _ _ q250 q251) :);
         have q272 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q124 q252 q271 :); have q276 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q20 q272 q275 :); (Cash.Proof.hfalse q276 :)
       exact Classical.byContradiction q277)
    exact g.localize hd (fwd _) (fwd _) (T.all _ _) (fun s t e a b =>
      ⟨_,_, T.all i s.r,T.all j t.r,T.prod_eq rfl e,
        hu' i hi s (closer _ a),hu' j hj t (closer _ b)⟩)

open Encoder Game

set_option maxHeartbeats 4000000 in
/-- Realize the row. -/
theorem make (G : Game K) [G.Live] {z : Zoom K} {g C w : ℝ} {x p : G.Signal}
    (fuel : Fuel z C) (hx : Width z w x) (hp : Width z w p)
    (hg : 32 ≤ g)
    (L : ℕ) (dyadic : ∃ k : ℕ, L = 2^k) :
    G.Win (4*L*exp (-g)) (fun U =>
      ∃ y : ℕ → G.Signal,
        (∀ i, i ≤ L → Width z (L*w + (L-1)*(2*C*g)) (y i)) ∧
        ∀ v ∈ U, Row L (exp (-g)) (v.e x) (v.e p) (fun i => v.e (y i))) := by
  have small : exp (-g) ≤ 1/8 := by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                     let q5 := Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps
                                     let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                     let q7 := Cash.Proof.node q6 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q8 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                     have q9 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                     have q10 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                     have q11 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                                       (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q8 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q9 q10
                                     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                     have q13 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                     have q14 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q11 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 7⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl) q12 q13
                                     have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                     have q16 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                     have q17 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 7⟩) rfl) q15 q16
                                     have q18 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                     have q19 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 8) q18
                                     have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q19 q15
                                     have q21 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
                                     have q22 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 8) q20) q21
                                     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-g))) q22 (@Cash.Proof.ajs ℝ _ _ _)
                                     have q25 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
                                     let q26 := Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps
                                     have q27 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q28 := Cash.Proof.both _ _ _ _ _ _ _ q25 q27 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) rfl
                                     have q30 := Cash.Proof.mulL _ _ _ _ _ _ q12 q29 (@Cash.Proof.aj ℝ _ _ _)
                                     have q32 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q33 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                     have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                     have q36 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) rfl
                                     have q37 := Cash.Proof.mulL _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj ℝ _ _ _)
                                     have q42 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                     have q43 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q44 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                     have q45 := Cash.L.log2Upper _ _ q8 (Cash.Proof.left1 _ _ _ _ _ q43 q44)
                                     have q46 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                     have q47 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                     have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q47 rfl
                                     have q49 := Cash.Proof.mulL _ _ _ _ _ _ q46 q48 (@Cash.Proof.aj ℝ _ _ _)
                                     have q50 := Cash.L.posScaleD _ _ _ 1 q42 q49 (Cash.L.packD _ _ q45)
                                     have q51 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q50
                                     have q52 := @Cash.Proof.hpos ℝ q4 (⟨103696755098898637, 0, 49999999⟩) rfl
                                     have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨103696755098898637, 0, 49999999⟩) (⟨103696755098898637, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                     have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨103696755098898637, 0, 49999999⟩) (⟨0, 2992055846, 0⟩) q47 rfl
                                     have q55 := Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ _ _ _)
                                     let q56 := Cash.Proof.pre g 1 Cash.Proof.eps
                                     have q57 := @Cash.Proof.cLeaf ℝ q4 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 g) q57
                                     have q59 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp (-g)))) q59
                                     let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                     have q62 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56) q61
                                     have q63 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q58 q60 q62) (And.right (Cash.L.Rules.exp (-g)))
                                     have q64 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q65 := @Cash.Proof.cLeaf ℝ q4 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q66 := Cash.Proof.both _ _ _ _ _ _ _ q64 q65 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
                                     have q68 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q6 q67) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q66 (Cash.L.packD _ _ q63))
                                     have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                     have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q56) rfl
                                     have q71 := @Cash.Proof.aj ℝ q4 q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
                                     have q72 := Cash.Proof.heqMul _ _ _ q68 (Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q71)
                                     have q73 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q51 q52 q55) q72 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q61 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q61)
                                       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                     have q74 := @Cash.Proof.cLeaf ℝ q4 q56 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                     have q75 := Cash.Proof.both _ _ _ _ _ _ _ q32 q74 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     have q76 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                     have q77 := Cash.Proof.both _ _ _ _ _ _ _ q76 q57 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     have q78 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                     have q79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q78
                                     have q80 := @Cash.Proof.ajs ℝ q4 q67 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                     have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 g) q79 q80
                                     have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q81 hg
                                     have q83 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                     have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q4 q56) rfl
                                     have q85 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q56)
                                     have q86 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q83 q84 q85) (Cash.L.negD _ _ 5 q77 (Cash.L.packD _ _ q82))
                                     have q87 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q56)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q75 q86)
                                     have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                     have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q56) rfl
                                     have q90 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q67
                                     have q91 := Cash.Proof.hmul _ _ _ _ _ q87 (@Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q88 q89 q90)
                                     have q92 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨103696755098898637, 0, 49999999⟩) (⟨0, 32, 0⟩) (⟨103696753498898637, 0, 49999999⟩) rfl
                                     have q93 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨103696753498898637, 0, 49999999⟩ Cash.Proof.eps) q61
                                     let q94 := Cash.Proof.node (Cash.Proof.leaf ⟨103696753498898637, 0, 49999999⟩ Cash.Proof.eps) q61
                                     have q95 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨103696755098898637, 0, 49999999⟩ Cash.Proof.eps) q61 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                       ⟨103696753498898637, 0, 49999999⟩ Cash.Proof.eps) q94 q92 q93
                                     have q96 := Cash.Proof.both _ _ _ _ _ _ _ q95 q65 (@Cash.Proof.azr ℝ q4 q94)
                                     have q97 := @Cash.Proof.aj ℝ q4 q94 (Cash.Proof.leaf ⟨0, 2992055846, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q98 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q73 q91 (Cash.Proof.left0 _ _ _ _ _ q96 q97)
                                     have q99 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                     have q100 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                     have q101 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q102 := Cash.L.log2Lower _ _ q8 (Cash.Proof.left0 _ _ _ _ _ q100 q101)
                                     have q103 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q104 := Cash.Proof.both _ _ _ _ _ _ _ q100 q103 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     have q105 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                     have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q47 rfl
                                     have q107 := Cash.Proof.mulL _ _ _ _ _ _ q105 q106 (@Cash.Proof.aj ℝ _ _ _)
                                     have q108 := Cash.L.posScaleD _ _ _ 2 q99 q107 (Cash.L.negD _ _ 1 q104 (Cash.L.packD _ _ q102))
                                     have q109 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                     have q110 := Cash.Proof.both _ _ _ _ _ _ _ q32 q109 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     have q111 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q110 q108)
                                     have q112 := @Cash.Proof.hpos ℝ q4 (⟨103696753498898637, 0, 49999999⟩) rfl
                                     have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨103696753498898637, 0, 49999999⟩) (⟨0, 103696753498898637, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                     have q114 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨103696753498898637, 0, 49999999⟩) (⟨2992055843, 0, 0⟩) q47 rfl
                                     have q115 := Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@Cash.Proof.aj ℝ _ _ _)
                                     have q116 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨103696753498898637, 0, 49999999⟩) (⟨0, 103696753498898637, 49999999⟩) rfl
                                     have q117 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨103696753498898637, 0, 49999999⟩ Cash.Proof.eps) q61 (Cash.Proof.leaf ⟨0, 103696753498898637, 49999999⟩ Cash.Proof.eps) Cash.Proof.z q61 q116
                                       (@Cash.Proof.azl ℝ q4 q61)
                                     have q118 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2992055846, 0⟩) (⟨2992055843, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                     have q119 := @Cash.Proof.aj ℝ q4 q61 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                     have q120 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q98 (Cash.Proof.hmul _ _ _ _ _ q111 q112 q115) (Cash.Proof.both _ _ _ _ _ _ _ q117 q118 q119)
                                     have q122 := fun (q1 : ¬rexp (-g) ≤ 1 / 8) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :); have q31 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4
                                       (⟨8, 0, 0⟩) rfl) q30 (Cash.L.negD _ _ 1 q28 (Cash.L.packD _ _ q24)) :); have q38 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 7⟩) rfl) q37 (Cash.L.negD _ _ _ q34 q31) :);
                                       have q40 := (fun (q3 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ q6 (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) q14
                                       (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left1 ℝ _ q6 _ _ _ q6 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q6)) _ _ _ _
                                       (@Cash.L.topD ℝ _ _) q17 q38 q3 rfl :); have q41 := (@Cash.L.unpackD ℝ q4 q7 Cash.Proof.Kind.gt (Cash.L.refute _ _ q40) :); have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q41 q120
                                       (@Cash.Proof.both ℝ _ q6 _ q61 _ _ _ _ q59 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q121 :)
                                     exact Classical.byContradiction q122)
  let d : Knife := ⟨1/2,exp (-g),exp_pos _,by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                               have q5 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q6 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 8) q5
                                               have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q6 q7
                                               have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-g))) q9
                                               have q11 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps))
                                               have q12 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 8) q8) q10 q11
                                               have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 small
                                               have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 7⟩) (⟨3, 0, 7⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q15 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 7⟩) rfl) q14
                                               have q16 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q17 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q16
                                               have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q17 q18
                                               have q20 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                               have q21 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q19) q20
                                               have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-g))) q21 (@Cash.Proof.ajs ℝ _ _ _)
                                               have q24 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨3, 0, 7⟩) (⟨0, 1, 1⟩) (⟨0, 1, 7⟩) rfl
                                               have q25 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps))
                                               have q28 := fun (q1 : ¬rexp (-g) < 1 / 2) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (Cash.Proof.negLT _ _ _ q1) :);
                                                 have q26 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q15 q23 (Cash.Proof.right0 _ _ _ _ _ q24 q25) :); have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q26
                                                 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q27 :)
                                               exact Classical.byContradiction q28),by (set_option backward.isDefEq.respectTransparency false in
                                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                        let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                                                        have q5 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                        have q6 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 8) q5
                                                                                        have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                        have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q6 q7
                                                                                        have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-g))) q9
                                                                                        have q11 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps))
                                                                                        have q12 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 8) q8) q10 q11
                                                                                        have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 small
                                                                                        have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 7⟩) (⟨3, 0, 7⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                        have q15 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 7⟩) rfl) q14
                                                                                        have q16 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                        have q17 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q16
                                                                                        have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                        have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q17 q18
                                                                                        have q20 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q19) (@Cash.Proof.normAtom ℝ q3 (rexp (-g))) (@Cash.Proof.aj ℝ _ _ _)
                                                                                        have q21 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q21
                                                                                        have q23 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                                                        have q24 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps))
                                                                                        have q25 := Cash.Proof.normSub _ _ _ _ _ q20 q22 (Cash.Proof.left0 _ _ _ _ _ q23 q24)
                                                                                        have q27 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨3, 0, 7⟩) (⟨0, 1, 1⟩) (⟨0, 1, 7⟩) rfl
                                                                                        have q28 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps))
                                                                                        have q31 := fun (q1 : ¬1 / 2 + rexp (-g) < 1) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
                                                                                          have q29 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q15 q26 (Cash.Proof.right0 _ _ _ _ _ q27 q28) :);
                                                                                          have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q29 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                                          (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q30 :)
                                                                                        exact Classical.byContradiction q31)⟩
  obtain ⟨k,rfl⟩ := dyadic
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_one,one_mul,sub_self,zero_mul,add_zero]
    exact Win.pure (by positivity) (fun _ =>
      ⟨fun i => if i = 0 then p else x,
       fun i _ => by dsimp only; split; exact hp; exact hx,
       fun _ _ => Row.single (exp_pos _).le (by simp) (by simp)⟩)
  | succ k ih =>
    rw [pow_succ']
    generalize hL : (2:ℕ)^k = L at *
    have pos : 1 ≤ L := hL ▸ Nat.one_le_pow _ _ (by decide)
    refine ih.bind (b := (∑ _i ∈ Finset.range (2*L+1), exp (-g))) ?_ ?_
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       let q3 := rexp (-g)
       let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       have q5 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 L pos
       have q6 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 1) q6
       let q8 : ℝ := Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps
       have q9 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast L)) q7 q9
       have q11 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
       have q12 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q10 q5) (Cash.Proof.right0 _ _ _ _ _ q6 q11)
       have q13 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q8) rfl
       have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 (Nat.cast L)) q13
       let q15 := Cash.Proof.pre q3 1 Cash.Proof.eps
       have q16 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q15)
       have q17 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q16 rfl
       have q18 := Cash.Proof.normMul _ _ _ _ _ q14 (@Cash.Proof.normAtom ℝ q4 q3) q17
       have q19 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q8) rfl
       have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 (Nat.cast L)) q19
       let q21 := Cash.Proof.leaf ⟨2, 0, 0⟩ q8
       have q22 := @Cash.Proof.ajs ℝ q4 q21 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
       have q23 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ q4 2 L) q20) (@Cash.Proof.normNat ℝ q4 1) q22
       have q24 := Eq.trans (@Cash.Rules.castNatAdd ℝ q4 (2 * L) 1) q23
       have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q15) rfl
       have q26 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q16 rfl
       let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
       let q28 := Cash.Proof.pre (Nat.cast L) 1 q15
       let q29 := Cash.Proof.leaf ⟨2, 0, 0⟩ q28
       have q30 := Cash.Proof.mulL _ _ _ _ _ _ q25 q26 (@Cash.Proof.aj ℝ q4 q27 q29)
       have q31 := Cash.Proof.normMul _ _ _ _ _ q24 (@Cash.Proof.normAtom ℝ q4 q3) q30
       have q32 := @Cash.Proof.aLeaf ℝ q4 q28 (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) rfl
       let q33 := Cash.Proof.leaf ⟨6, 0, 0⟩ q28
       have q34 := Cash.Proof.right1 _ _ _ _ _ q32 (@Cash.Proof.aj ℝ q4 q27 q33)
       have q35 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
       have q36 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q8) rfl
       have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (Eq.trans (@Cash.Rules.castNatMul ℝ q4 2 L) q20) q36
       have q38 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q16 rfl
       let q39 := Cash.Proof.leaf ⟨8, 0, 0⟩ q28
       have q40 := @Cash.Proof.normMul ℝ _ (4 * Nat.cast (2 * L)) q3 (Cash.Proof.leaf ⟨8, 0, 0⟩ q8) q27 q39 q37 (@Cash.Proof.normAtom ℝ q4 q3) q38
       have q41 := @Cash.Proof.aLeaf ℝ q4 q28 (⟨6, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 2, 0⟩) rfl
       let q42 := Cash.Proof.leaf ⟨0, 2, 0⟩ q28
       have q43 := Cash.Proof.left1 _ _ _ _ _ q41 (@Cash.Proof.aj ℝ q4 q27 q42)
       have q44 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q18 q31 q34) (Cash.Proof.normNeg _ _ _ q40 q35) q43
       have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
       have q47 := Cash.Proof.preB (Nat.cast L) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 q15)
       have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q47 rfl
       let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
       let q50 := Cash.Proof.pre (Nat.cast L) 2 q15
       have q51 := @Cash.Proof.ajs ℝ q4 q49 (Cash.Proof.leaf ⟨0, 2, 0⟩ q50)
       have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q53 (@Cash.Proof.azr ℝ q4 q27)
       have q55 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (exp_pos (-g))
       have q56 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q12 q55 q46
       have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) (@Eq.refl Bool true)
       have q58 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q49 (Cash.Proof.leaf ⟨8, 0, 0⟩ Cash.Proof.eps) q39 q56 (@Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl) q57
       have q59 := @Cash.Proof.aLeaf ℝ q4 q28 (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨6, 0, 0⟩) rfl
       have q60 := @Cash.Proof.left1 ℝ _ q27 q42 q39 q33 (Cash.Proof.node q27 q33) q59 (@Cash.Proof.aj ℝ q4 q27 q33)
       have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q15) rfl
       have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) (@Cash.Proof.epsL ℝ q4 q28) (@Eq.refl Bool true)
       let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
       have q65 := @Cash.Proof.aj ℝ q4 q64 (Cash.Proof.leaf ⟨0, 6, 0⟩ q28)
       have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q47 rfl
       let q67 := Cash.Proof.leaf ⟨6, 0, 0⟩ q50
       have q68 := Cash.Proof.mulR _ _ _ _ _ _ q46 q66 (@Cash.Proof.ajs ℝ q4 q49 q67)
       have q69 := @Cash.Proof.aLeaf ℝ q4 q28 (⟨0, 6, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) rfl
       let q70 := Cash.Proof.leaf ⟨0, 5, 0⟩ q28
       have q71 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q67 q64) q70
       have q72 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q64 q67) q69 q71
       have q73 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q62 q63 q65) q68 q72
       have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
       have q76 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) q75
       have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
       have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
       have q79 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q21
       have q80 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q10 q5) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q79)
       have q81 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) rfl
       have q82 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q21
       have q83 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q76 q80 (Cash.Proof.right0 _ _ _ _ _ q81 q82)
       have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 q28) rfl
       have q85 := @Cash.Proof.mulR ℝ _ q27 q42 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27 q42 (Cash.Proof.node q27 q42) q25 q84 (@Cash.Proof.aj ℝ q4 q27 q42)
       have q86 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) q47 rfl
       let q87 := Cash.Proof.leaf ⟨0, 4, 0⟩ q50
       have q88 := Cash.Proof.mulR _ _ _ _ _ _ q26 q86 (@Cash.Proof.ajs ℝ q4 q29 q87)
       have q89 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q90 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q27 q87) q89 (@Cash.Proof.azr ℝ q4 (Cash.Proof.node q87 q27))
       have q92 := @Cash.Proof.aLeaf ℝ q4 q50 (⟨6, 0, 0⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) rfl
       have q93 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q94 := Cash.Proof.leaf ⟨2, 0, 0⟩ q50
       have q95 := Cash.Proof.both _ _ _ _ _ _ _ q92 q93 (@Cash.Proof.azr ℝ q4 q94)
       have q96 := Cash.Proof.left0 _ _ _ _ _ q95 (@Cash.Proof.aj ℝ q4 q94 q70)
       have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
       have q99 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q49 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ q28) q56 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q98
       have q100 := @Cash.Proof.aLeaf ℝ q4 q28 (⟨0, 5, 0⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q101 := @Cash.Proof.aj ℝ q4 q94 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
       have q104 := fun (q1 : ¬4 * Nat.cast L * q3 + Nat.cast (2 * L + 1) * q3 ≤ 4 * Nat.cast (2 * L) * q3) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
         have q52 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q12 q45 (Cash.Proof.mulR _ _ _ _ _ _ q46 q48 q51) :); have q61 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 q58 q60 :);
         have q74 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q10 q5) q61 q73 :); have q91 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q83 q45 (Cash.Proof.mulL _ _ _ _ _ _ q85 q88 q90) :);
         have q97 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q74 q91 q96 :); have q102 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q97 q99 (Cash.Proof.left1 _ _ _ _ _ q100 q101) :);
         have q103 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q52 q102 (@Cash.Proof.both ℝ _ _ q49 q94 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q50 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true))
         (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q103 :)
       exact Classical.byContradiction q104)
    rintro U ⟨u,wid,hrow⟩
    let s := Finset.range (2*L+1)
    have sub (i) (h : i ∈ s) : i - L ≤ L := by
      have := Finset.mem_range.mp h
      omega
    have mem (i) (h : i ≤ 2*L) : i ∈ s := Finset.mem_range.mpr (by omega)
    refine (Win.batchOn (fun i hi =>
      (G.tie fuel (d := d) hg le_rfl
        (wid (min i L) (min_le_right ..)) (wid _ (sub i hi))).win)).map ?_
    intro V h vu
    choose! v wv hv using h
    refine ⟨v,fun i hi => (wv i (mem i hi)).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q3 := 2 * C * g
                                                      let q4 := Nat.cast L * w + (Nat.cast L - 1) * q3
                                                      let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                      have q6 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre w 1 Cash.Proof.eps)
                                                      have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q6) rfl
                                                      have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) (@Cash.Proof.normAtom ℝ q5 w) q7
                                                      have q9 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre C 1 Cash.Proof.eps)
                                                      have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q9 rfl
                                                      have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 C) q10
                                                      have q12 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre g 1 Cash.Proof.eps)
                                                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q12) rfl
                                                      have q14 := Cash.Proof.normMul _ _ _ _ _ q11 (@Cash.Proof.normAtom ℝ q5 g) q13
                                                      let q15 := Cash.Proof.pre C 1 (Cash.Proof.pre g 1 Cash.Proof.eps)
                                                      have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 q15) rfl
                                                      have q17 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q15)
                                                      have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q17 rfl
                                                      let q19 := Cash.Proof.leaf ⟨0, 2, 0⟩ q15
                                                      let q20 := Cash.Proof.pre (Nat.cast L) 1 q15
                                                      have q21 := @Cash.Proof.ajs ℝ q5 q19 (Cash.Proof.leaf ⟨2, 0, 0⟩ q20)
                                                      have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _)
                                                        (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q14 (Cash.Proof.mulL _ _ _ _ _ _ q16 q18 q21)
                                                      have q23 := Cash.Proof.normAdd _ _ _ _ _ q8 q22 (@Cash.Proof.right1 ℝ _ _ q19 _ _ _ (@Cash.Proof.aj ℝ _ _ q19) (@Cash.Proof.aj ℝ _ _ _))
                                                      have q24 := @Cash.Proof.aLeaf ℝ q5 q20 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                      let q25 := Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre w 1 Cash.Proof.eps)
                                                      have q26 := @Cash.Proof.aLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have q27 := @Cash.Proof.aLeaf ℝ q5 q15 (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
                                                      have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.aj ℝ _ _ _)
                                                      let q29 := Cash.Proof.leaf ⟨4, 0, 0⟩ q20
                                                      let q30 := Cash.Proof.leaf ⟨2, 0, 0⟩ q25
                                                      have q31 := @Cash.Proof.aj ℝ q5 q29 (Cash.Proof.node q30 (Cash.Proof.leaf ⟨0, 4, 0⟩ q15))
                                                      have q32 := Cash.Proof.normAdd _ _ _ _ _ q23 q23 (Cash.Proof.both _ _ _ _ _ _ _ q24 q28 q31)
                                                      have q33 := @Cash.Proof.aLeaf ℝ q5 q15 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                      have q34 := @Cash.Proof.left1 ℝ _ q30 (Cash.Proof.leaf ⟨0, 4, 0⟩ q15) (Cash.Proof.leaf ⟨2, 0, 0⟩ q15) q19 (Cash.Proof.node q30 q19) q33 (@Cash.Proof.aj ℝ q5 q30 q19)
                                                      have q35 := @Cash.Proof.aj ℝ q5 q29 (Cash.Proof.node q30 q19)
                                                      have q36 := Cash.Proof.normAdd _ _ _ _ _ q32 q14 (Cash.Proof.left1 _ _ _ _ _ q34 q35)
                                                      have q37 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)
                                                      have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q37 rfl
                                                      have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (Nat.cast L)) q38
                                                      have q40 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q6) rfl
                                                      have q41 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ q5 2 L) q39) (@Cash.Proof.normAtom ℝ q5 w) q40
                                                      have q42 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q42
                                                      have q44 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                      have q45 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ q5 2 L) q39) q43 q44
                                                      have q46 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q17 rfl
                                                      have q47 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                        ⟨2, 0, 0⟩ q15) q19 q29 (Cash.Proof.node q29 q19) q16 q46 (@Cash.Proof.ajs ℝ q5 q19 q29)
                                                      have q48 := Cash.Proof.normAdd _ _ _ _ _ q41 (Cash.Proof.normMul _ _ _ _ _ q45 q14 q47) (@Cash.Proof.right1 ℝ _ q29 q19 q30 _ _ (@Cash.Proof.aj ℝ q5 q30 q19) q35)
                                                      have q49 := @Cash.Proof.cLeaf ℝ q5 q20 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                      have q50 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                      have q51 := @Cash.Proof.cLeaf ℝ q5 q15 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                      have q53 := Cash.Proof.both _ _ _ _ _ _ _ q49 q52 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                      have q54 := Cash.Proof.normSub _ _ _ _ _ q36 (Cash.Proof.normNeg _ _ _ q48 q53) q53
                                                      have q57 := fun (q1 : ¬q4 + q4 + q3 ≤ Nat.cast (2 * L) * w + (Nat.cast (2 * L) - 1) * q3) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54
                                                        (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q56 := (Cash.Proof.hadd _ _ _ _ _ q55 (@Cash.Proof.hz ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q56 :)
                                                      exact Classical.byContradiction q57)),?_⟩
    intro t ht
    exact Row.double (d := d) (hrow t (vu ht)) pos (fun _ => t.pos _) rfl small (fun i hi =>
      ⟨min i L, i-L, min_le_right .., sub i (mem i hi), by omega,hv i (mem i hi) t ht⟩)

end Crown
end OAI.NumberTheory.RankCircuits.Sharp
