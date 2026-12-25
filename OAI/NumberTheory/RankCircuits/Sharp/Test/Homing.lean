-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Routing
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Frozen
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Perturb

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open NumberField Encoder Real Spectrum

namespace Radio

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {p : Nat.Primes} {α : Type} [Finite α]
  (u : Radio K S p α)

variable {ϖ : 𝓞 K} {soft : Bool} {m L : ℕ} {a g : ℝ} {b : Band}
    {d : Design K} {l : Layout L d}

/-- Per lane, abstract postcondition of the perturbation gate
localized at one radio. -/
def Chord (l : Layout L d) (ϖ : 𝓞 K) (soft : Bool) (m : ℕ)
    (a : ℝ) (b : Band) (g : ℝ)
    (msg : α → d.M) (x : d.I → α → 𝓞 K) (y z : α → 𝓞 K) :=
  Lane.Upshot l ϖ soft m a b g
    (fun v => u.hear (v ∘ msg)) (fun i => u.hear (x i)) (u.hear y) (u.hear z)

variable {u} {msg : α → d.M} {x : d.I → α → 𝓞 K} {y z : α → 𝓞 K}

lemma Chord.routed
    (h : u.Chord l ϖ soft m a b g msg x y z)
    (hs : Scale m L a) :
    u.Routed soft m L a b b (exp (-g))
      (fun v : d.M → 𝓞 K => v ∘ msg) d.band x y :=
  ⟨hs,(exp_pos _).le,fun _ o base sensor =>
    Lane.Upshot.track h o ⟨base,fun _ supply s near =>
      (Routed.routing (hs.pos.trans_le hs.lower) o.pos s.pos near supply).elim
        (sensor _ s)⟩⟩

lemma Chord.tie
    (h : u.Chord l ϖ soft m a b g msg x y z)
    (c : u.R.Hue) (tie : ∀ i, u.Frozen c (x i - d.goal i ∘ msg)) :
    u.Frozen c (y-z) :=
  (u.like ..).mp (Lane.Upshot.specialize h c (fun i => (u.like ..).mpr (tie i)))

variable {u : Radio K S two α} {r : ℕ}

/-- Decode sum of pure prefix and booster. -/
lemma Decoder.resolve (dec : u.Decoder ϖ r)
    (k : ℕ) (f : Fin L → α → 𝓞 K) (boost : α → 𝓞 K)
    (lift : ∀ j a b, (2:𝓞 K)^k ∣ f j a - f j b → f j a = f j b)
    (z : Fin L → u.R.A)
    (pure : ∀ j, Crown.Pure L (u.hear (f j)) (z j))
    (quiet : dec.hue.ink.On ((∑ j, (ϖ:K)^j.val • z j) + (2^(k*L):K) • u.hear boost)) :
    (∀ j, u.Frozen dec.hue (f j)) ∧ u.Frozen dec.hue boost := by
  let g := ∑ j, (ϖ:K)^j.val • z j
  let t := (2^(k*L):K) • u.hear boost
  have lg : dec.layers.Level 0 g :=
    Stage.Layers.Level.sum (fun j _ =>
      (dec.decoding.power j.val ((pure j).level _ _ (dec.level_zero _))).lower (Nat.zero_le _))
  have lt : dec.layers.Level (L*(k*r)) t := by
    rw [← mul_assoc,mul_comm L k]
    exact dec.level_two_pow (k*L) boost

  have paid : dec.layers.Level (L*(k*r)) g :=
    dec.decoding.transfer (Stage.Port.On.neg lt) lg (by
      rw [Stage.Hue.Like,sub_neg_eq_add]; exact quiet)
  have hf j : u.Frozen dec.hue (f j) :=
    (dec.frozen_quiet _).mpr (dec.quiet_of_digit k _
      (dec.decoding.recover pure (fun _ => dec.level_zero _) paid j) (lift j))
  have hg : dec.hue.ink.On g :=
    Stage.Port.On.sum (fun j _ =>
      ((pure j).quiet _ ((u.frozen_oa ..).mp (hf j))).smul dec.hue.ideal.scalar _)
  change dec.hue.ink.On (g+t) at quiet
  have ht : dec.hue.ink.On t := by simpa using quiet.sub hg
  refine ⟨hf,(u.frozen_oa ..).mpr ?_⟩
  have hb := ht.smul dec.hue.ideal.scalar ((2:K)^(k*L))⁻¹
  dsimp only [t] at hb
  rwa [inv_smul_smul₀ (pow_ne_zero _ (by norm_num : (2:K) ≠ 0))] at hb

/-- Tag band contains a strictly smaller band still spanning
more than one octave. -/
lemma octave (c : Band) (h : 2*c.a < c.b) :
    ∃ k : Band, k.Inside c ∧ 2*k.a < k.b := by
  obtain ⟨d,lo,hi⟩ := exists_between h
  obtain ⟨e,he,he'⟩ := exists_between (show c.a < d/2 by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                          have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                          have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                                          let q6 := Cash.Proof.pre d 1 Cash.Proof.eps
                                                          have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                          have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 d) q5 q7
                                                          have q9 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                          have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 d 2) q8) q9
                                                          let q11 := Cash.Proof.pre c.a 1 Cash.Proof.eps
                                                          have q12 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 1⟩ q6)
                                                          have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c.a) q10 q12
                                                          have q15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q11) rfl
                                                          have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 c.a) q15
                                                          have q17 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                          have q18 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 2, 0⟩ q11)
                                                          have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 d) (Cash.Proof.normNeg _ _ _ q16 q17) q18
                                                          have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 lo
                                                          have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q11) rfl
                                                          have q22 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 1⟩ q6)
                                                          have q23 := Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q21 q7 q22)
                                                          have q24 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q25 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                          have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                          have q28 := fun (q1 : ¬c.a < d / 2) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (Cash.Proof.negLT _ _ _ q1) :);
                                                            have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q23 q26 :); (Cash.Proof.hfalse q27 :)
                                                          exact Classical.byContradiction q28))
  have pos := c.pos.trans he
  exact ⟨⟨e,d,pos,by (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q3
                      have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
                      have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 e) q4 q5
                      have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps))
                      have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 e) q8 q9
                      have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 pos
                      have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q14 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q13
                      have q15 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps)
                      have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q15 rfl
                      have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q14 q16
                      have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre e 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 e) q18
                      have q20 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps))
                      have q21 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 d 2) q17) q19 q20
                      have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 he'
                      have q23 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre e 1 Cash.Proof.eps)
                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q23 rfl
                      have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                      have q26 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
                      have q27 := Cash.Proof.hmul _ _ _ _ _ q22 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q24 q25 q26)
                      have q28 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre e 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q29 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
                      have q30 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q27 (Cash.Proof.right0 _ _ _ _ _ q28 q29)
                      have q31 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q32 := Cash.Proof.both _ _ _ _ _ _ _ q18 q31 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q34 := fun (q1 : ¬e < d) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :); have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q30 q32 :);
                        (Cash.Proof.hfalse q33 :)
                      exact Classical.byContradiction q34)⟩,⟨he,hi⟩,show 2*e<d by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                   let q4 := Cash.Proof.pre e 1 Cash.Proof.eps
                                                                                   have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
                                                                                   have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 e) q5
                                                                                   let q7 := Cash.Proof.pre d 1 Cash.Proof.eps
                                                                                   have q8 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 d) q8
                                                                                   have q10 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                                                                   have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                   have q13 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q12
                                                                                   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                                                                                   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 d) q13 q14
                                                                                   have q16 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 e) q16
                                                                                   have q18 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                                                   have q19 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 d 2) q15) q17 q18
                                                                                   have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 he'
                                                                                   have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                                                                   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                                                                                   have q23 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                                                                                   have q24 := Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q21 q22 q23)
                                                                                   have q25 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                   have q26 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                   have q29 := fun (q1 : ¬2 * e < d) => have q11 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q9 q10)
                                                                                     (Cash.Proof.negLT _ _ _ q1) :); have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q24 q27 :); (Cash.Proof.hfalse q28 :)
                                                                                   exact Classical.byContradiction q29)⟩

variable [PrismAPI] {A B C : ℝ} {table : Responses K}

/-- Installed pad sensors force center comparisons too, enabling
recovery of the message and sensors. -/
lemma Chord.collapse (dec : u.Decoder ϖ r)
    (h : u.Chord l ϖ soft m a b g msg x y z)
    (valid : l.Valid ϖ soft m a b g A B C table)
    (v : FinEmb K two)
    (installed : ∀ i ∈ d.pad, ∃ c : Band, 2*c.a < c.b ∧
      u.Tagged v c 1 (d.goal i ∘ msg))
    (tie : ∀ i, u.Frozen dec.hue (x i - d.goal i ∘ msg))
    (gone : u.Frozen dec.hue z) :
    u.Frozen dec.hue msg ∧ ∀ i, u.Frozen dec.hue (x i) := by
  have pad (i) : u.Frozen dec.hue ((d.goal - d.center) i ∘ msg) := by
    by_cases hi : i ∈ d.pad
    · obtain ⟨c,big,hc⟩ := installed i hi
      obtain ⟨j,hj,big⟩ := octave c big
      rw [dec.frozen_quiet]
      refine dec.pad (d.center i ∘ msg) _ (fun s => valid.divisible i hi (msg s))
        (fun s => (valid.gap i (msg s)).imp_right And.right) v j big ?_
      rw [show d.center i ∘ msg + (d.goal - d.center) i ∘ msg = d.goal i ∘ msg by ext; simp]
      exact fun F => (u.tagged_iff ..).mp hc F j hj

    · have e s := (valid.gap i s).resolve_right (fun hh => hi hh.1)
      exact fun _ _ _ => (e _).trans (e _).symm

  have cmp i : dec.hue.Like (u.hear (x i)) (u.hear (d.center i ∘ msg)) :=
    ((u.like ..).mpr (tie i)).trans ((u.like ..).mpr (pad i))
  have hy : dec.hue.ink.On (u.hear y) :=
    ((u.like ..).mpr (h.tie dec.hue tie)).ink ((u.frozen_oa ..).mp gone)

  obtain ⟨front,pure,agreement⟩ := Lane.Upshot.decode h dec.hue cmp
  obtain ⟨hp,hb⟩ := dec.resolve l.k (fun j => l.p j ∘ msg) (l.r ∘ msg)
    (fun j s t => valid.lift j (msg s) (msg t)) front pure (agreement.symm.ink hy)

  have hm : u.Frozen dec.hue msg := fun _ _ blind =>
    valid.injective (Prod.ext (hb blind)
      (Prod.ext (funext (fun j => hp j blind)) (funext (fun i => pad i blind))))
  exact ⟨hm,fun i s t blind => by simpa [hm blind] using tie i blind⟩

end Radio

end OAI.NumberTheory.RankCircuits.Sharp
