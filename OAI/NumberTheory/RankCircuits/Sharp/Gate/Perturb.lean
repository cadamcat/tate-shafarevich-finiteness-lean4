-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Lane
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Vocabulary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Lane

open Real NumberField Module Encoder Stage Token

variable {K : Type} [Field K] {R : Stage K} {Ω : Type}
    {d : Design K} {m L : ℕ} {ϖ : 𝓞 K} {soft : Bool} {a g : ℝ} {b : Band}

/-- Sources of tracking supply: baseline tracking for all message
codes, and one-token tracking in windows around requested log frequencies
for sensors meeting the request. -/
structure Supply (soft : Bool) (a : ℝ) (b : Band) (g : ℝ)
    (msg : (d.M → 𝓞 K) → R.A) (X : d.I → R.A)
    (T : R.Track) (z : ℝ) : Prop where
  base v : T.On 0 (msg v)
  sensor {u : ℝ} {i : d.I} : 0 < u → Supplies soft a g b u (d.band i) →
    T.Window 1 (z + log u) (exp (-4*g)) (X i)

/-- Propagation guarantee for Y (generic output) and Z
(slim output). -/
structure Upshot (l : Layout L d) (ϖ : 𝓞 K)
    (soft : Bool) (m : ℕ) (a : ℝ) (b : Band) (g : ℝ)
    (msg : (d.M → 𝓞 K) → R.A) (X : d.I → R.A)
    (Y Z : R.A) : Prop where
  track {T : R.Track} (o : R.Point) :
    Supply soft a b g msg X T (log o.r - log L) → T.port m o.r (o.e Y)
  specialize (h : R.Hue) :
    (∀ i, h.Like (X i) (msg (d.goal i))) → h.Like Y Z
  decode (h : R.Hue) :
    (∀ i, h.Like (X i) (msg (d.center i))) →
    ∃ U : Fin L → R.A,
      (∀ j, Crown.Pure L (msg (l.p j)) (U j)) ∧
      h.Like Y ((∑ j, ((ϖ:K)^j.val) • U j) +
        (2^(l.k*L) : K) • msg l.r)

/-- Prefix contribution. -/
structure Front (l : Layout L d) (ϖ : 𝓞 K)
    (soft : Bool) (m : ℕ) (a : ℝ) (b : Band) (g : ℝ)
    (msg : (d.M → 𝓞 K) → R.A) (X : d.I → R.A)
    (P : R.A) : Prop where
  track {T : R.Track} (o : R.Point) :
    Supply soft a b g msg X T (log o.r - log L) → T.port m o.r (o.e P)
  decode (h : R.Hue) :
    (∀ i, h.Like (X i) (msg (d.center i))) →
    ∃ U : Fin L → R.A,
      (∀ j, Crown.Pure L (msg (l.p j)) (U j)) ∧
      h.Like P (∑ j, ((ϖ:K)^j.val) • U j)

/-- Message and sensor signals. -/
structure Input (d : Design K) (Ω : Type) where
  msg : Ω → d.M
  x : d.I → Ω → 𝓞 K
  admissible i s : Admissible d i (x i s - d.center i (msg s))

variable {l : Layout L d}

abbrev Input.message (dta : Input d Ω) (w : Watch K Ω) (v : d.M → 𝓞 K) :=
  w.oe (v ∘ dta.msg)

abbrev Input.sensor (dta : Input d Ω) (w : Watch K Ω) (i : d.I) :=
  w.oe (dta.x i)

def Input.bit (dta : Input d Ω) (j : l.T) : Ω → K :=
  fun s => l.bit j (dta.msg s)

/-- Token contribution (includes original bit, not just error). -/
structure Boost (dta : Input d Ω) (w : Watch K Ω)
    (soft : Bool) (m : ℕ) (a : ℝ) (b : Band) (g : ℝ)
    (j : l.T) (y : Bool → Ω → K) : Prop where
  track {T : w.R.Track} (o : w.R.Point) :
    Supply soft a b g (dta.message w) (dta.sensor w) T (log o.r - log L) →
    T.port m o.r (o.e (w.e (y false)))
  specialize (h : w.R.Hue) :
    (∀ i, h.Like (dta.sensor w i) (dta.message w (d.goal i))) →
    h.Like (w.e (y false)) (w.e (y true))
  bit (h : w.R.Hue) :
    (∀ i, h.Like (dta.sensor w i) (dta.message w (d.center i))) →
    h.Like (w.e (y false)) (w.e (dta.bit j))

variable [NumberField K] (G : Game K) [G.Live]
    {A B C : ℝ} {table : Responses K}

open Game

def frontWidth (l : Layout L d) (B g : ℝ) :=
  L*l.z + B*L*(g + log L)

/-- Prefix input staffing and propagation. -/
lemma front (f : Crown.Fuel ϖ) (hs : Scale m L a) (hg : 32 ≤ g)
    (valid : l.Valid ϖ soft m a b g A f.B C table)
    (dta : Input d G.Ω) :
    G.Get (g+1) (fun U =>
      ∃ p : G.Ω → 𝓞 K,
        (∀ s (σ : Arch K), ‖σ (p s)‖ ≤ exp (frontWidth l f.B g)) ∧
        (∀ w ∈ U, Front l ϖ soft m a b g (dta.message w) (dta.sensor w) (w.oe p))) := by
  choose i supply center sm using valid.pre
  have hx j s (σ : Arch K) : ‖σ (dta.x (i j) s)‖ ≤ exp l.z := by
    simpa only [add_sub_cancel] using
      sm j (dta.msg s) _ (dta.admissible (i j) s) σ
  refine (f.integral G hs hg hx (p := fun j => l.p j ∘ dta.msg)
    (fun j s => valid.size j (dta.msg s))
    (t := fun j => tint ϖ m j) Crown.Fuel.tint_factor).map ?_
  rintro U ⟨p,wp,h⟩
  have hl : 1 ≤ L := hs.pos.trans_le hs.lower
  refine ⟨p,fun s σ => (wp s σ).trans (exp_le_exp.mpr ?_), ?_⟩
  · have hl' : 0 ≤ log L := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q4 : ℝ := Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps
                                have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                have q6 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
                                have q7 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q9 := Cash.Proof.both _ _ _ _ _ _ _ q7 q8 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q10 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q11 := Cash.Proof.both _ _ _ _ _ _ _ q3 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q12 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 L hl
                                have q13 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) q7) (@Cash.Proof.ajs ℝ _ _ _)) q12
                                have q14 := Cash.L.negD _ _ 6 q9 (Cash.L.negD _ _ 5 q11 (Cash.L.packD _ _ q13))
                                have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (log (Nat.cast L))) q16
                                have q18 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps))
                                have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q17 q18
                                have q22 := fun (q1 : ¬0 ≤ log (Nat.cast L)) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (Cash.Proof.negLE _ _ _ q1) :);
                                  (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q3 q5)
                                     (@Cash.Proof.azr ℝ _ _) _ 1 5 2 (@Cash.L.topD ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)) q6 q14 (Cash.L.negD _ _ 1 q15 (Cash.L.packD _ _ q20)) rfl :)
                                exact Classical.byContradiction q22)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     let q2 := Crown.budget f.C f.W
     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q4
     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q5 (@Cash.Proof.ajs ℝ _ _ _)
     have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Crown.Fuel.budget_ok K qi1 ϖ f)
     have q8 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q7 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q4 (@Cash.Proof.azl ℝ _ _))
     have q9 := @Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 L hl
     have q10 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) q4) (@Cash.Proof.ajs ℝ _ _ _)) q9
     have q11 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps))
     have q12 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q10 (Cash.Proof.right0 _ _ _ _ _ q4 q11)
     have q13 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Nat.cast L) _ _ _ 1 q13) rfl
     have q15 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q8 q12 q14
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q17 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q16
     have q18 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
     have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q18
     have q20 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
     have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 g) q19 q20
     have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 hg
     have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) hl'
     have q24 := Cash.Proof.hadd _ _ _ _ _ q22 q23 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q25 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q17 q24 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q18 (@Cash.Proof.azl ℝ _ _))
     have q26 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps)
     have q27 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q26)
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 (@Eq.refl Bool true)
     have q29 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps)
     have q30 := Cash.Proof.preL (Nat.cast L) _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q29)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 (@Eq.refl Bool true)
     have q32 := Cash.Proof.mulR _ _ _ _ _ _ q28 q31 (@Cash.Proof.aj ℝ _ _ _)
     have q33 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q15 q25 q32
     have q34 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre l.z 1 Cash.Proof.eps)
     have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q34) rfl
     have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast L)) (@Cash.Proof.normAtom ℝ q3 l.z) q35
     have q37 := Cash.Proof.normAdd _ _ _ _ _ q36 (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normMul ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 (Nat.cast L)) q14) (@Cash.Proof.normAdd ℝ _ g _ _ _ _
       (@Cash.Proof.normAtom ℝ q3 g) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _)) q32) (@Cash.Proof.ajs ℝ _ _ _)
     have q38 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps)
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) q38 rfl
     have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 1000) (@Cash.Proof.normAtom ℝ q3 q2) q39
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (Cash.Proof.preR (Nat.cast L) _ _ _ 1 q13) rfl
     have q42 := Cash.Proof.normMul _ _ _ _ _ q40 (@Cash.Proof.normAtom ℝ q3 (Nat.cast L)) q41
     have q43 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 g) (@Cash.Proof.normAtom ℝ q3 (log (Nat.cast L))) (@Cash.Proof.aj ℝ _ _ _)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) q27 rfl
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) q30 rfl
     let q46 := Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre q2 1 (Cash.Proof.pre g 1 Cash.Proof.eps))
     let q47 := Cash.Proof.leaf ⟨1000, 0, 0⟩ q46
     let q48 := Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre q2 1 (Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps))
     let q49 := Cash.Proof.leaf ⟨1000, 0, 0⟩ q48
     have q50 := Cash.Proof.mulR _ _ _ _ _ _ q44 q45 (@Cash.Proof.aj ℝ q3 q47 q49)
     have q51 := Cash.Proof.normMul (Crown.Fuel.B f * Nat.cast L) _ _ _ _ q42 q43 q50
     have q52 := Cash.Proof.normAdd _ _ _ _ _ q36 q51 (@Cash.Proof.ajs ℝ _ _ _)
     have q53 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre l.z 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := @Cash.Proof.cLeaf ℝ q3 q46 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
     have q55 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
     have q56 := @Cash.Proof.both ℝ _ q47 q49 (Cash.Proof.leaf ⟨0, 1000, 0⟩ q46) (Cash.Proof.leaf ⟨0, 1000, 0⟩ q48) Cash.Proof.z Cash.Proof.z Cash.Proof.z q54 q55 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q57 := Cash.Proof.both _ _ _ _ _ _ _ q56 q53 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q58 := @Cash.Proof.aLeaf ℝ q3 q46 (⟨1, 0, 0⟩) (⟨0, 1000, 0⟩) (⟨0, 999, 0⟩) rfl
     have q59 := @Cash.Proof.aLeaf ℝ q3 q48 (⟨1, 0, 0⟩) (⟨0, 1000, 0⟩) (⟨0, 999, 0⟩) rfl
     let q60 := Cash.Proof.leaf ⟨0, 999, 0⟩ q46
     let q61 := Cash.Proof.leaf ⟨0, 999, 0⟩ q48
     have q62 := Cash.Proof.both _ _ _ _ _ _ _ q58 q59 (@Cash.Proof.aj ℝ q3 q60 q61)
     have q63 := Cash.Proof.both _ _ _ _ _ _ _ q62 q53 (@Cash.Proof.azr ℝ q3 (Cash.Proof.node q60 q61))
     have q64 := Cash.Proof.normSub _ _ _ _ _ q37 (Cash.Proof.normNeg _ _ _ q52 q57) q63
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 999, 0⟩) (⟨1, 0, 998⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q46) (@Eq.refl Bool true)
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 999, 0⟩) (⟨1, 0, 998⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q48) (@Eq.refl Bool true)
     have q68 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q46) (Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
     have q71 := fun (q1 : ¬Nat.cast L * l.z + q2 * Nat.cast L * (g + log (Nat.cast L)) ≤ frontWidth l (Crown.Fuel.B f) g) => have q65 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q64 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q69 := (Cash.Proof.hmul _ _ _ _ _ q65 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 998⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q66 q67 q68) :); have q70 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q33 q69
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q46 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q48 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q70 :)
     exact Classical.byContradiction q71)

  intro w hw
  constructor
  · intro T o sup
    refine (h w hw).track T o ?_ (fun j => sup.base (l.p j))
    intro j
    simpa only [log_one,add_zero] using sup.sensor zero_lt_one (supply j)
  · intro c cmp
    refine (h w hw).specialize c ?_
    intro j
    have eq : liftO (d.center (i j) ∘ dta.msg) =
        (tint ϖ m j : K) • liftO (l.p j ∘ dta.msg) := by
      funext s; simp [liftO,center]
    simpa only [Input.message,Watch.oe,eq,map_smul] using cmp (i j)

/-- Token output size condition in the layout contract. -/
def Sized (dta : Input d Ω) (m : ℕ) (A : ℝ) (table : Responses K)
    (j : l.T) (y : Bool → Ω → K) :=
  ∀ h s,
    y h s - dta.bit j s ∈ table (l.atTok j) ∧
    (Zoom.focus (l.atTok j).focus).Bound
      (tokError m A (l.atTok j).t (h || (l.atTok j).thin)) (y h s - dta.bit j s)

omit [NumberField K] in
/-- Stated bound for one feed slot implies a focus bound on its error. -/
private lemma feed_size {c : K} {addr : Address K} (hc : Half c)
    (x : 𝓞 K) {w} (h : c * x ∈ addr.pool ∧ ‖addr.focus (c * x)‖ ≤ exp w) :
    c * x ∈ addr.pool ∧ (Zoom.focus addr.focus).Bound w (c*x) :=
  ⟨h.1,hc.mul (.integral x), fun _ e => (show _ = addr.focus from e) ▸ h.2⟩

/-- Token staffing. The special version takes slots directly from
the message goals rather than sensor readings. -/
lemma boost (hA : 1 ≤ A) (hs : Scale m L a)
    (valid : l.Valid ϖ soft m a b g A B C table)
    (dta : Input d G.Ω) (j : l.T)
    (vocab : Vocabulary A m L (l.atTok j) (table (l.atTok j))) :
    G.Get (l.atTok j).t (fun U =>
      ∃ y, Sized dta m A table j y ∧
        ∀ w ∈ U, Boost dta w soft m a b g j y) := by
  choose i supplies c hc using
    fun u : Slot A => valid.booster j u.val u.property.1 u.property.2
  let X : Bool → d.I → G.Ω → 𝓞 K := fun t i =>
    if t then d.goal i ∘ dta.msg else dta.x i
  have bit : Bit (dta.bit j) := by
    intro s
    rcases valid.bits j (dta.msg s) with h|h <;> simp [Input.bit,h]
  have eq (u : Slot A) :
      dta.bit j = c u • liftO (d.center (i u) ∘ dta.msg) :=
    funext fun s => ((hc u).center (dta.msg s)).symm
  let x t u := c u • liftO (X t (i u))
  have req : Request (l.atTok j) (dta.bit j) x := by
    refine ⟨bit, ?_⟩
    intro t u s
    have e : x t u s - dta.bit j s =
        c u * ((X t (i u) s - d.center (i u) (dta.msg s) : 𝓞 K) : K) := by
      rw [eq u]
      simp [x,liftO,mul_sub]
    rw [e]
    apply feed_size (hc u).half
    cases t
    · exact (hc u).normal _ (dta.admissible _ _)
    · exact (hc u).special _
  refine (vocab G inferInstance _ x req).map ?_
  rintro U ⟨y,sy,g⟩
  refine ⟨y,sy,fun w hw => ?_⟩
  constructor
  · intro T o sup
    have mb : T.On 0 (w.e (dta.bit j)) := by
      let v (s : d.M) : 𝓞 K := l.bit j s
      have e : dta.bit j = liftO (v ∘ dta.msg) := by
        funext s; simp [Input.bit,liftO,v]
      rw [e]; exact sup.base v
    refine (g w hw).track (log o.r - log L) mb ?_ o ?_
    · intro u
      have pos : 0 < u.val := (one_div_pos.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                    have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre A 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 A) q3
                                                    have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre A 1 Cash.Proof.eps))
                                                    have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                                    have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q8
                                                    have q10 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                    have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A) q9 q10
                                                    have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 hA
                                                    have q13 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A 1 Cash.Proof.eps))
                                                    have q14 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q12 (Cash.Proof.right0 _ _ _ _ _ q8 q13)
                                                    have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre A 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q17 := fun (q1 : ¬0 < A) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :);
                                                      have q16 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q14 q15 :); (Cash.Proof.hfalse q16 :)
                                                    exact Classical.byContradiction q17) : 0 < A)).trans_le u.property.1
      dsimp only [x]
      rw [map_smul]
      exact ((sup.sensor pos (supplies u)).shrink
        (by (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1 qi2 qi3 _
             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
             let q3 := (l.atTok j).t
             let q4 := rexp (-4 * q3)
             let q5 := rexp (-4 * qi2)
             have q6 := @Layout.Valid.tokens _ _ qi3 _ _ _ _ _ _ _ _ _ _ _ _ _ valid j
             let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
             let q8 := Cash.Proof.pre qi2 1 Cash.Proof.eps
             have q9 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 qi2) q9
             have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q10 (@Cash.Proof.ajs ℝ _ _ _)
             have q12 := @Cash.Proof.certify _ q7 Cash.Proof.Kind.ge _ _ _ q11 q6
             have q13 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
             have q15 := @Cash.Proof.cLeaf ℝ q7 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q16 := Cash.Proof.both _ _ _ _ _ _ _ q13 q15 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
             have q17 := @Cash.Proof.cLeaf ℝ q7 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q18 := Cash.Proof.both _ _ _ _ _ _ _ q9 q17 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
             have q19 := Cash.L.negD _ _ 6 q18 (Cash.L.negD _ _ 5 q16 (Cash.L.packD _ _ q12))
             have q20 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)) Cash.Proof.Kind.ge q19
             have q21 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
             have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 4) q21
             have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q7 q14) rfl
             have q24 := Cash.Proof.normMul _ _ _ _ _ q22 (@Cash.Proof.normAtom ℝ q7 q3) q23
             let q25 := log q4
             let q26 := Cash.Proof.pre q25 1 Cash.Proof.eps
             have q27 := @Cash.Proof.cLeaf ℝ q7 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q25) q27
             let q29 := Cash.Proof.leaf ⟨0, 4, 0⟩ q14
             let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
             have q31 := Cash.Proof.normSub _ _ _ _ _ q24 q28 (@Cash.Proof.ajs ℝ q7 q29 q30)
             have q32 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q31 (And.right (Cash.L.Rules.exp (-4 * q3)))
             have q33 := @Cash.Proof.cLeaf ℝ q7 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q34 := @Cash.Proof.cLeaf ℝ q7 q14 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
             let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
             let q36 := Cash.Proof.leaf ⟨4, 0, 0⟩ q14
             have q37 := @Cash.Proof.both ℝ _ q30 q29 q35 q36 Cash.Proof.z Cash.Proof.z Cash.Proof.z q33 q34 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
             have q38 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q35 q36) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q37 (Cash.L.packD _ _ q32))
             have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q7 q26) (@Eq.refl Bool true)
             have q40 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q14) rfl
             have q41 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 3⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
             have q42 := Cash.Proof.heqMul _ _ _ q38 (Cash.Proof.mulL _ _ _ _ _ _ q39 q40 q41)
             have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q7 q8) rfl
             have q44 := Cash.Proof.normMul _ _ _ _ _ q22 (@Cash.Proof.normAtom ℝ q7 qi2) q43
             let q45 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
             have q46 := @Cash.Proof.cLeaf ℝ q7 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log q5)) q46
             let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
             have q49 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 4, 0⟩ q8) q48
             have q50 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q44 q47 q49) (And.right (Cash.L.Rules.exp (-4 * qi2)))
             have q51 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
             have q52 := @Cash.Proof.cLeaf ℝ q7 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
             have q54 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
             have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q7 q45) rfl
             have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ _ _ _)
             have q57 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 3⟩) rfl) q56 (Cash.L.negD _ _ 4 q53 (Cash.L.packD _ _ q50))
             have q58 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 3⟩ q45)) Cash.Proof.Kind.eq q57
             have q59 := Cash.Proof.hadd _ _ _ _ _ q42 q58 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
             let q61 := Cash.Proof.node q35 q48
             have q62 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
               (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-4 * qi2)))
             let q63 := Cash.Proof.pre q5 1 Cash.Proof.eps
             have q64 := @Cash.Proof.cLeaf ℝ q7 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q64
             let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)
             let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
             have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q65 (@Cash.Proof.aj ℝ q7 q66 q67)
             have q70 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normAtom ℝ q7 q25)
             have q71 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 (log q5))
             have q72 := @Cash.Proof.cLeaf ℝ q7 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q73 := @Cash.Proof.left1 ℝ _ q66 q67 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) Cash.Proof.z q66 q72 (@Cash.Proof.azr ℝ q7 q66)
             have q74 := Cash.Proof.left1 _ _ _ _ _ q52 (@Cash.Proof.azr ℝ q7 q35)
             have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q7 q26) rfl
             have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q7 q45) rfl
             have q80 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 3⟩ q26) (Cash.Proof.leaf ⟨0, 1, 3⟩ q45)
             have q84 := fun (q1 : ¬q4 ≤ q5) => have q69 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68 (Cash.Proof.negLE _ _ _ q1) :); have q76 := (fun (q60 : Cash.L.D q61 6) =>
               Cash.L.OrderBox.conflict _ _ _ _ _ _ q70 q71 q73 q74 _ 1 1 _ (@Cash.L.topD ℝ q7 q66) (Cash.L.packD _ _ q62) (Cash.L.packD _ _ q69) q60 (@Eq.refl Bool true) :); have q77 := (@Cash.L.unpackD ℝ q7 q61 Cash.Proof.Kind.gt
               (Cash.L.refute _ _ q76) :); have q81 := (Cash.Proof.hmul _ _ _ _ _ q77 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q78 q79 q80) :);
               have q82 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q59 q81 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q26 _ _ (@Eq.refl Bool true))
               (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q45 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
               have q83 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q82 q16 :); (Cash.Proof.hfalse q83 :)
             exact Classical.byContradiction q84))).smul _
    · rw [sub_add_cancel,sub_self,abs_zero]
      exact (radius_pos _ hs.pos).le
  · intro h cmp
    apply (g w hw).cross
    intro u
    simp only [x,map_smul]
    exact (cmp (i u)).smul _
  · intro h cmp
    apply (g w hw).base
    intro u
    rw [eq u]
    simp only [x,map_smul]
    exact (cmp (i u)).smul _

def targetWidth (d : Design K) (soft : Bool) (L : ℕ) (g C : ℝ) (special : Bool) :=
  d.v + L * if soft && !special then C*g else exp (-g)

lemma assemble
    (valid : l.Valid ϖ soft m a b g A B C table)
    (dta : Input d Ω)
    (p : Ω → 𝓞 K)
    (wp : ∀ s (σ : Arch K), ‖σ (p s)‖ ≤ exp (frontWidth l B g))
    (y : l.T → Bool → Ω → K)
    (wy : ∀ j, Sized dta m A table j (y j))
    (t : Bool) :
    ∃ z : Ω → 𝓞 K, (∀ s, Cube (targetWidth d soft L g C t) (z s)) ∧
      liftO z = liftO p + (2^(l.k*L) : K) • ∑ j, l.coeff j • y j t := by
  choose z eq cube using fun s => valid.output (p s) (wp s)
    (dta.msg s) t (fun j => y j t s - dta.bit j s)
    (fun j => ⟨(wy j t s).1,(wy j t s).2.integral⟩)
    (fun j => (wy j t s).2.norm _ rfl)
  refine ⟨z,cube,?_⟩
  funext s
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,liftO,eq,Layout.answer,mul_sub,
    Finset.sum_sub_distrib,Input.bit,valid.repr,add_sub_cancel]

lemma combine
    (valid : l.Valid ϖ soft m a b g A B C table)
    (dta : Input d Ω) (w : Watch K Ω)
    {p : w.R.A}
    (hp : Front l ϖ soft m a b g (dta.message w) (dta.sensor w) p)
    {y : l.T → Bool → Ω → K}
    (hy : ∀ j, Boost dta w soft m a b g j (y j))
    {z : Bool → w.R.A}
    (eq : ∀ t, z t = p + (2^(l.k*L) : K) • ∑ j, l.coeff j • w.e (y j t)) :
    Upshot l ϖ soft m a b g (dta.message w) (dta.sensor w) (z false) (z true) where
  track {T} o sup := by
    rw [eq,map_add,map_smul,map_sum]
    refine (hp.track o sup).add (T.scalar _ _ (Port.sum _ ?_) _)
    intro j _
    rw [map_smul]
    exact T.scalar _ _ ((hy j).track o sup) _
  specialize h cmp := by
    rw [eq,eq]
    exact .add (.refl _) (.smul (.sum (fun j _ => ((hy j).specialize h cmp).smul _)) _)
  decode h cmp := by
    obtain ⟨u,pu,e⟩ := hp.decode h cmp
    have bit : liftO (l.r ∘ dta.msg) = ∑ j, l.coeff j • dta.bit j := by
      funext s; simp [Input.bit,liftO,valid.repr]
    refine ⟨u,pu,?_⟩
    simp only [eq,Input.message,Watch.oe,bit,map_sum,map_smul]
    exact e.add (.smul (.sum (fun j _ => ((hy j).bit h cmp).smul _)) _)

set_option maxHeartbeats 4000000 in
/-- Transaction on a lane of the perturbation gate. -/
theorem perturb (f : Crown.Fuel ϖ) (hs : Scale m L a) (hA : 32 ≤ A) (hg : A ≤ g)
    (vocab : ∀ addr : Address K, A ≤ addr.t → Vocabulary A m L addr (table addr))
    (valid : l.Valid ϖ soft m a b g A f.B C table)
    (dta : Input d G.Ω) :
    G.Win (0.9 * (finrank ℚ K * L * exp (-g))) (fun U =>
      ∃ z : Bool → G.Ω → 𝓞 K,
        (∀ t s, Cube (targetWidth d soft L g C t) (z t s)) ∧
        ∀ w ∈ U, Upshot l ϖ soft m a b g
          (dta.message w) (dta.sensor w) (w.oe (z false)) (w.oe (z true))) := by
  refine (((front G f hs (hA.trans hg) valid dta).win.both (Win.batch
    (fun j => (boost G (by (set_option backward.isDefEq.respectTransparency false in
                            let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre A 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 A) q3
                            have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre A 1 Cash.Proof.eps))
                            have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
                            have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31, 0, 0⟩) (⟨31, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                            have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨31, 0, 0⟩) rfl) q8
                            have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                            have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 32) q10
                            have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                            have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A) q11 q12
                            have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 hA
                            have q15 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨31, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A 1 Cash.Proof.eps))
                            have q17 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 q14 (Cash.Proof.right0 _ _ _ _ _ q15 q16)
                            have q18 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre A 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q22 := fun (q1 : ¬1 ≤ A) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :); have q21 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q17 q20 :);
                              (Cash.Proof.hfalse q21 :)
                            exact Classical.byContradiction q22)) hs valid dta j
      (vocab _ (hg.trans (valid.tokens j)))).win))).weaken ?_).map ?_
  · have hl : 1 ≤ L := hs.pos.trans_le hs.lower
    have d0 : 0 < finrank ℚ K := Module.finrank_pos
    have e : exp (-(g+1)) ≤ 0.4 * (finrank ℚ K * L * exp (-g)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                      rename_i qi1 qi2 _
                                                                      let q2 := rexp (-(g + 1))
                                                                      have q3 := @to_charZero _ _ qi2
                                                                      let q4 : ℝ := Nat.cast (finrank ℚ K)
                                                                      let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                      let q7 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                                      let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                      let q9 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
                                                                      let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                                      have q11 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q12 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q6 q8)
                                                                      have q13 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                                                                      have q14 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                      have q15 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q6) (@Cash.Proof.normOne ℝ q6) q14
                                                                      have q16 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q17 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q15 q16
                                                                      have q18 := @Cash.Proof.ajs ℝ q6 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                      have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q17 q18
                                                                      have q20 := @Cash.Proof.sendGap ℝ q6 ℕ (Cash.embeddingNat ℝ) 0 (finrank ℚ K) rfl d0
                                                                      have q21 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q19 q20)
                                                                      have q22 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q23 := Cash.Proof.both _ _ _ _ _ _ _ q11 q22 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q24 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q25 := Cash.Proof.both _ _ _ _ _ _ _ q16 q24 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q26 := Cash.L.negD _ _ 6 q25 (Cash.L.negD _ _ 5 q23 q21)
                                                                      have q28 := fun (q5 : Cash.L.D q10 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8)
                                                                        (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q12 (@Cash.Proof.azr ℝ q6 q10) _ 1 5 _ (@Cash.L.topD ℝ q6 q8) q13 q26 q5 rfl
                                                                      have q29 := @Cash.L.unpackD ℝ q6 q10 Cash.Proof.Kind.ge (Cash.L.refute _ _ q28)
                                                                      have q30 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                                                      have q31 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                      have q32 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q33 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                      have q34 := Cash.L.log2Upper _ _ q31 (Cash.Proof.left1 _ _ _ _ _ q32 q33)
                                                                      have q35 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                      have q36 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                      have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q36 rfl
                                                                      have q38 := Cash.Proof.mulL _ _ _ _ _ _ q35 q37 (@Cash.Proof.aj ℝ _ _ _)
                                                                      have q39 := Cash.L.posScaleD _ _ _ 1 q30 q38 (Cash.L.packD _ _ q34)
                                                                      have q40 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                        (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q39
                                                                      have q41 := @Cash.Proof.hpos ℝ q6 (⟨24174248199807583519, 0, 4166649999999⟩) rfl
                                                                      have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨24174248199807583519, 0, 4166649999999⟩) (⟨24174248199807583519, 0, 4166649999999⟩)
                                                                        (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                      have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨24174248199807583519, 0, 4166649999999⟩) (⟨0, 697521350402, 83332⟩) q36 rfl
                                                                      have q44 := Cash.Proof.mulL _ _ _ _ _ _ q42 q43 (@Cash.Proof.aj ℝ _ _ _)
                                                                      let q46 := Cash.Proof.pre q4 1 (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps))
                                                                      let q47 := Cash.Proof.leaf ⟨2, 0, 4⟩ q46
                                                                      let q48 := Cash.Proof.pre (Cash.L.Lg q47) 1 Cash.Proof.eps
                                                                      let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                                                                      let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                                                                      let q51 := Cash.Proof.pre (Cash.L.Lg q50) 1 Cash.Proof.eps
                                                                      let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                                                                      let q53 := Cash.Proof.node (Cash.Proof.node q49 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q52)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                      have q54 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 4⟩) (⟨1, 0, 0⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsL ℝ q6 q46) rfl
                                                                      have q55 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q56 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q57 := Cash.Proof.both _ _ _ _ _ _ _ q32 q56 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q58 := Cash.Proof.left1 _ _ _ _ _ q57 (@Cash.Proof.azr ℝ q6 q49)
                                                                      have q59 := Cash.Proof.both _ _ _ _ _ _ _ q58 q55 (@Cash.Proof.azr ℝ q6 q49)
                                                                      have q60 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.ratio ℝ _ _ _ _ _ _ _ _ q31 (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                                                                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                        (@Cash.Proof.azr ℝ _ _))) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q50) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q47) q54 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                        (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) q59
                                                                      have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 4⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsR ℝ q6 q46) rfl
                                                                      have q63 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps)
                                                                      have q64 := Cash.Proof.preL q4 _ _ _ 1 (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q63)
                                                                      have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 (@Eq.refl Bool true)
                                                                      let q67 : ℝ := Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps
                                                                      let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 q67)
                                                                      have q71 := fun (q69 : Cash.L.D q8 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8)
                                                                        (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q12 (@Cash.Proof.azr ℝ q6 q10) _ 1 5 _ q69 q13 q26 (@Cash.L.topD ℝ q6 q10) rfl
                                                                      let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
                                                                      have q74 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q6 q73)
                                                                      have q75 := @Cash.Proof.cLeaf ℝ q6 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q76 := Cash.Proof.both _ _ _ _ _ _ _ q16 q75 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q77 := @Cash.Proof.cLeaf ℝ q6 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q78 := Cash.Proof.both _ _ _ _ _ _ _ q11 q77 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q79 := @Cash.Proof.sendCmp ℝ q6 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 L hl
                                                                      have q80 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q73 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) q16)
                                                                        (@Cash.Proof.ajs ℝ _ q73 _)) q79
                                                                      have q81 := Cash.L.negD _ _ 6 q76 (Cash.L.negD _ _ 5 q78 (Cash.L.packD _ _ q80))
                                                                      have q83 := fun (q72 : Cash.L.D q73 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q73)
                                                                        (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q74 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q72 q13 q81 (@Cash.L.topD ℝ _ _) rfl
                                                                      have q84 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q67)
                                                                      have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                                                                      have q87 := fun (q66 : Cash.L.D q68 6) => Cash.L.Product.conflict _ _ _ q85 _ _ _ (Cash.L.refute _ _ q71) (Cash.L.refute _ _ q83) q66 (@Eq.refl Bool true)
                                                                      have q88 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                        (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
                                                                      have q90 := fun (q62 : Cash.L.D q50 6) => Cash.L.Product.conflict _ _ _ q65 _ 1 _ (Cash.L.refute _ _ q87) (Cash.L.packD _ _ q88) q62 rfl
                                                                      have q91 := @Cash.L.weaken ℝ _ q50 1 3 rfl (Cash.L.refute _ _ q90)
                                                                      have q92 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 4⟩) rfl) q61 q91
                                                                      have q93 := fun (q45 : Cash.L.D q53 3) => Cash.L.orClash _ _ _ _ q60 q92 q45
                                                                      have q94 := @Cash.L.unpackD ℝ q6 q53 Cash.Proof.Kind.eq (Cash.L.refute _ _ q93)
                                                                      have q95 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨24174248199807583519, 0, 4166649999999⟩ Cash.Proof.eps) q49
                                                                      have q96 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 697521350402, 83332⟩) (⟨0, 1, 0⟩)
                                                                        (⟨0, 697521433735, 83332⟩) rfl
                                                                      have q97 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 697521433735, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q52
                                                                      let q98 := Cash.Proof.node (Cash.Proof.leaf ⟨24174248199807583519, 0, 4166649999999⟩ Cash.Proof.eps) q49
                                                                      let q99 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 697521433735, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q52
                                                                      have q100 := Cash.Proof.both _ _ _ _ _ _ _ q95 (Cash.Proof.right0 _ _ _ _ _ q96 q97) (@Cash.Proof.aj ℝ q6 q98 q99)
                                                                      have q101 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q98 q99) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                        ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                      have q102 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q40 q41 q44) q94 (Cash.Proof.right0 _ _ _ _ _ q100 q101)
                                                                      have q103 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                                      have q104 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                      have q105 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q104 rfl
                                                                      have q106 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                      have q107 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q106 rfl
                                                                      have q108 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                                                      have q109 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                      have q110 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q103 q31 (@Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q105 q107
                                                                        (Cash.Proof.left1 _ _ _ _ _ q108 q109) (@Eq.refl Bool true)
                                                                      have q111 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 193493⟩) (⟨1, 0, 0⟩) q36 rfl
                                                                      have q112 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                      have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193493⟩) (⟨0, 83333, 193493⟩) q112 rfl
                                                                      have q114 := Cash.Proof.mulL _ _ _ _ _ _ q111 q113 (@Cash.Proof.aj ℝ _ _ _)
                                                                      have q115 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 193493⟩) rfl) q114 (Cash.L.packD _ _ q110)
                                                                      have q116 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                        (Cash.Proof.leaf ⟨0, 83333, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q115
                                                                      have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨193494, 0, 83332⟩) (⟨193494, 0, 83332⟩) q36 rfl
                                                                      have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 193493⟩) (⟨193494, 0, 83332⟩) (⟨0, 1, 0⟩) q112 rfl
                                                                      have q119 := Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@Cash.Proof.aj ℝ _ _ _)
                                                                      have q120 := Cash.Proof.hmul _ _ _ _ _ q116 (@Cash.Proof.hpos ℝ q6 (⟨193494, 0, 83332⟩) rfl) q119
                                                                      let q122 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
                                                                      let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q122
                                                                      have q124 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 4⟩) rfl) q61 (Cash.L.refute _ _ q90)
                                                                      have q125 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                      have q126 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q6 10)
                                                                      have q127 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                      have q128 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 9⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                      have q129 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 4) (Cash.Proof.invConst _ _ _ q126 q127) q128
                                                                      have q130 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (Nat.cast 4) (10 ^ 1)) q129
                                                                      have q131 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q6 4 1) q130) (@Cash.Proof.normMul ℝ _ _ _ q68 _ q50
                                                                        (@Cash.Proof.normMul ℝ _ q4 _ q8 q73 q68 (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ _ _) q85) (@Cash.Proof.normAtom ℝ _ _) q65) q54
                                                                      have q132 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨2, 0, 4⟩) (⟨0, 2, 4⟩) rfl
                                                                      have q133 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (Cash.Proof.normNeg _ _ _ q131 q132) (@Cash.Proof.ajs ℝ _ _ _)
                                                                      have q135 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨0, 2, 4⟩) (⟨2, 0, 4⟩) rfl
                                                                      let q136 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                                      have q137 := @Cash.Proof.cLeaf ℝ q6 q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q138 := Cash.Proof.both _ _ _ _ _ _ _ q135 q137 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q139 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 4⟩) (⟨5, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q46) rfl
                                                                      have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 1⟩) (⟨0, 5, 1⟩) (@Cash.Proof.epsR ℝ q6 q136) (@Eq.refl Bool true)
                                                                      have q141 := @Cash.Proof.aj ℝ q6 q50 (Cash.Proof.leaf ⟨0, 5, 1⟩ q136)
                                                                      have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 1⟩) (⟨2, 0, 4⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q136) rfl
                                                                      let q144 := Cash.Proof.leaf ⟨0, 1, 0⟩ q136
                                                                      have q145 := Cash.Proof.mulL _ _ _ _ _ _ q61 q143 (@Cash.Proof.aj ℝ q6 q47 q144)
                                                                      have q147 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 (log q2))
                                                                      have q148 := @Cash.Proof.cLeaf ℝ q6 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q136
                                                                      have q150 := @Cash.Proof.left1 ℝ _ q47 q144 q149 Cash.Proof.z q47 q148 (@Cash.Proof.azr ℝ q6 q47)
                                                                      have q151 := @Cash.Proof.cLeaf ℝ q6 q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q152 := Cash.Proof.left1 _ _ _ _ _ q151 (@Cash.Proof.azr ℝ q6 q49)
                                                                      have q155 := @Cash.Proof.cLeaf ℝ q6 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q156 := Cash.Proof.both _ _ _ _ _ _ _ q155 q151 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      let q157 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
                                                                      let q158 := Cash.Proof.leaf ⟨1, 0, 0⟩ q122
                                                                      let q161 := Cash.Proof.pre (Cash.L.Lg q73) 1 Cash.Proof.eps
                                                                      let q162 := Cash.Proof.leaf ⟨1, 0, 0⟩ q161
                                                                      let q163 := Cash.Proof.pre (Cash.L.Lg q68) 1 Cash.Proof.eps
                                                                      let q164 := Cash.Proof.leaf ⟨0, 1, 0⟩ q163
                                                                      let q165 := Cash.Proof.node q162 (Cash.Proof.node q10 q164)
                                                                      have q166 := @Cash.Proof.cLeaf ℝ q6 q161 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q167 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      let q168 := Cash.Proof.leaf ⟨1, 0, 0⟩ q163
                                                                      have q169 := Cash.Proof.left0 _ _ _ _ _ q167 (@Cash.Proof.azl ℝ q6 q168)
                                                                      have q170 := Cash.Proof.both _ _ _ _ _ _ _ q166 q169 (@Cash.Proof.azl ℝ q6 q168)
                                                                      have q171 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q73)
                                                                        (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q68) q85 (@Cash.Proof.ajs ℝ q6 q10 q162) q170
                                                                      have q172 := @Cash.L.weaken ℝ _ q68 1 3 rfl (Cash.L.refute _ _ q87)
                                                                      have q173 := @Cash.Proof.cLeaf ℝ q6 q161 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q174 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q175 := @Cash.Proof.cLeaf ℝ q6 q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      let q176 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                                      have q177 := @Cash.Proof.both ℝ _ q10 q164 q176 q168 Cash.Proof.z Cash.Proof.z Cash.Proof.z q174 q175 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q178 := Cash.Proof.both _ _ _ _ _ _ _ q173 q177 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q180 := fun (q160 : Cash.L.D q165 3) => Cash.L.orClash _ _ _ _ q171 q172 (Cash.L.negD _ _ _ q178 q160)
                                                                      have q181 := @Cash.L.unpackD ℝ q6 q165 Cash.Proof.Kind.eq (Cash.L.refute _ _ q180)
                                                                      have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q161) (@Eq.refl Bool true)
                                                                      have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) (@Eq.refl Bool true)
                                                                      have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q163) (@Eq.refl Bool true)
                                                                      let q185 := Cash.Proof.node q176 q168
                                                                      have q186 := @Cash.Proof.mulL ℝ _ q10 q164 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q176 q168 q185 q183 q184 (@Cash.Proof.aj ℝ q6 q176 q168)
                                                                      let q187 := Cash.Proof.leaf ⟨0, 1, 0⟩ q161
                                                                      have q188 := Cash.Proof.mulL _ _ _ _ _ _ q182 q186 (@Cash.Proof.aj ℝ q6 q187 q185)
                                                                      have q190 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q187
                                                                      let q191 := Cash.Proof.node (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q187
                                                                      have q192 := Cash.Proof.right1 _ _ _ _ _ q190 (@Cash.Proof.aj ℝ q6 q157 q191)
                                                                      have q193 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q158
                                                                      let q194 := Cash.Proof.node q158 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                      have q195 := Cash.Proof.right1 _ _ _ _ _ q193 (@Cash.Proof.aj ℝ q6 q176 q194)
                                                                      let q196 := Cash.Proof.node q176 q194
                                                                      have q197 := Cash.Proof.right0 _ _ _ _ _ q195 (@Cash.Proof.aj ℝ q6 q196 q168)
                                                                      have q198 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q157 q191) (Cash.Proof.node q196 q168)
                                                                      have q200 := Cash.Proof.right1 _ _ _ _ _ q55 (@Cash.Proof.azr ℝ q6 q158)
                                                                      have q201 := Cash.Proof.right1 _ _ _ _ _ q200 (@Cash.Proof.aj ℝ q6 q176 q158)
                                                                      let q202 := Cash.Proof.node q176 q158
                                                                      have q203 := Cash.Proof.right0 _ _ _ _ _ q201 (@Cash.Proof.aj ℝ q6 q202 q168)
                                                                      have q204 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨24174248199807583519, 0, 4166649999999⟩ Cash.Proof.eps)
                                                                      have q205 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 697521433735, 83332⟩)
                                                                        (⟨193494, 0, 83332⟩) (⟨0, 697521240241, 83332⟩) rfl
                                                                      let q206 := Cash.Proof.node q52 q187
                                                                      have q207 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 697521240241, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q206
                                                                      have q208 := Cash.Proof.both _ _ _ _ _ _ _ q205 (@Cash.Proof.aj ℝ q6 q52 q187) q207
                                                                      let q209 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 697521240241, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q206
                                                                      have q210 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨24174248199807583519, 0, 4166649999999⟩ Cash.Proof.eps) q209
                                                                      have q211 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q155 q204) q208 q210
                                                                      have q212 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨24174248199807583519, 0, 4166649999999⟩ Cash.Proof.eps) q209) (Cash.Proof.node q202 q168)
                                                                      have q216 := fun (q214 : Cash.L.D q162 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q73)
                                                                        (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q74 (@Cash.Proof.azr ℝ q6 q162) _ 1 5 _ (@Cash.L.topD ℝ q6 q73) q13 q81 q214 rfl
                                                                      have q217 := @Cash.L.unpackD ℝ q6 q162 Cash.Proof.Kind.ge (Cash.L.refute _ _ q216)
                                                                      have q218 := @Cash.Proof.cLeaf ℝ q6 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q219 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q2)) q218
                                                                      let q220 := Cash.Proof.pre g 1 Cash.Proof.eps
                                                                      have q221 := @Cash.Proof.cLeaf ℝ q6 q220 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q222 := Cash.Proof.both _ _ _ _ _ _ _ q16 q221 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q223 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normOne ℝ q6) (@Cash.Proof.ajs ℝ _ _ _)) q222
                                                                      let q224 := Cash.Proof.leaf ⟨0, 1, 0⟩ q220
                                                                      have q225 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q224) q123
                                                                      have q226 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q223 q219 q225) (And.right (Cash.L.Rules.exp (-(g + 1))))
                                                                      have q227 := @Cash.Proof.cLeaf ℝ q6 q220 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q228 := Cash.Proof.both _ _ _ _ _ _ _ q11 q227 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q229 := Cash.Proof.both _ _ _ _ _ _ _ q228 q151 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q230 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q220)) q158) Cash.Proof.Kind.eq
                                                                        (Cash.L.negD _ _ 4 q229 (Cash.L.packD _ _ q226))
                                                                      have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q122) rfl
                                                                      have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                      have q233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q220) rfl
                                                                      have q234 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q224
                                                                      have q235 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q232 q233 q234) q231 q225
                                                                      have q236 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                                                      have q237 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                      have q238 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                      have q239 := Cash.L.log2Lower _ _ q31 (Cash.Proof.left0 _ _ _ _ _ q237 q238)
                                                                      have q240 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q241 := Cash.Proof.both _ _ _ _ _ _ _ q237 q240 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q242 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                      have q243 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q36 rfl
                                                                      have q244 := Cash.Proof.mulL _ _ _ _ _ _ q242 q243 (@Cash.Proof.aj ℝ _ _ _)
                                                                      have q245 := Cash.L.posScaleD _ _ _ 2 q236 q244 (Cash.L.negD _ _ 1 q241 (Cash.L.packD _ _ q239))
                                                                      have q246 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                        (⟨50000000, 0, 34657358⟩) rfl
                                                                      have q247 := Cash.Proof.both _ _ _ _ _ _ _ q16 q246 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q248 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                        (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q247 q245)
                                                                      have q249 := @Cash.Proof.hpos ℝ q6 (⟨24174244033157583519, 0, 4166649999999⟩) rfl
                                                                      have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨24174244033157583519, 0, 4166649999999⟩) (⟨0, 24174244033157583519, 4166649999999⟩)
                                                                        (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                      have q251 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨24174244033157583519, 0, 4166649999999⟩) (⟨697521240241, 0, 83332⟩) q36 rfl
                                                                      have q252 := Cash.Proof.mulL _ _ _ _ _ _ q250 q251 (@Cash.Proof.aj ℝ _ _ _)
                                                                      have q253 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 24174244033157583519, 4166649999999⟩) (⟨0, 24174248199807583519, 4166649999999⟩) rfl
                                                                      have q254 := @Cash.Proof.ajs ℝ q6 q224 (Cash.Proof.leaf ⟨697521240241, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                      let q255 := Cash.Proof.node (Cash.Proof.leaf ⟨697521240241, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q224
                                                                      have q256 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 24174248199807583519, 4166649999999⟩ Cash.Proof.eps) q255
                                                                      have q257 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 24174248199807583519, 4166649999999⟩ Cash.Proof.eps) q255) q123
                                                                      have q258 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q253 q254 q256) q257
                                                                      have q259 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q230 q235) (Cash.Proof.hmul _ _ _ _ _ q248 q249 q252) q258
                                                                      have q260 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q217 q259 (@Cash.Proof.right0 ℝ _ _ q123 q162 _ _ (@Cash.Proof.right1 ℝ _ _ q255 q162 _ _
                                                                        (@Cash.Proof.ajs ℝ _ q162 q255) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q123))
                                                                      have q261 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 g) q221
                                                                      let q262 := Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps
                                                                      have q263 := @Cash.Proof.cLeaf ℝ q6 q262 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q264 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (rexp (-g)))) q263
                                                                      let q265 := Cash.Proof.leaf ⟨0, 1, 0⟩ q262
                                                                      have q266 := Cash.Proof.normSub _ _ _ _ _ q261 q264 (@Cash.Proof.aj ℝ q6 q224 q265)
                                                                      have q267 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q266 (And.right (Cash.L.Rules.exp (-g)))
                                                                      have q268 := @Cash.Proof.cLeaf ℝ q6 q262 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q269 := Cash.Proof.both _ _ _ _ _ _ _ q227 q268 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q270 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q220) (Cash.Proof.leaf ⟨1, 0, 0⟩ q262)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q269
                                                                        (Cash.L.packD _ _ q267))
                                                                      let q272 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                                                                      let q273 := Cash.Proof.node q272 (Cash.Proof.node q265 q164)
                                                                      have q275 := fun (q271 : Cash.L.D q273 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ q68 _ q50 q168 _ q272 _ q273
                                                                        (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q68) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q6 (log (rexp (-g)))))
                                                                        (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q50) q65 (@Cash.Proof.ajs ℝ _ q168 _) (@Cash.Proof.left1 ℝ _ q272 _ _ _ q272
                                                                        (@Cash.Proof.both ℝ _ q265 q164 _ q168 _ _ _ q268 q175 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q272))) q91 q271
                                                                      have q276 := @Cash.L.unpackD ℝ q6 q273 Cash.Proof.Kind.eq (Cash.L.refute _ _ q275)
                                                                      have q277 := Cash.Proof.hadd _ _ _ _ _ q270 q276 (@Cash.Proof.both ℝ _ _ _ q272 _ _ q164 _ (@Cash.Proof.aj ℝ _ _ q272) (@Cash.Proof.right0 ℝ _ q265 q164 _ _ q164 q263
                                                                        (@Cash.Proof.azl ℝ _ q164)) (@Cash.Proof.aj ℝ _ _ q164))
                                                                      have q278 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨697521240241, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                      let q279 := Cash.Proof.node q272 q162
                                                                      have q280 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨697521240241, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q279
                                                                      have q281 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q227 q278) (@Cash.Proof.ajs ℝ q6 q162 q272) q280
                                                                      let q282 := Cash.Proof.node (Cash.Proof.leaf ⟨697521240241, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q279
                                                                      have q283 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 24174248199807583519, 4166649999999⟩ Cash.Proof.eps) q282
                                                                      have q284 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 24174248199807583519, 4166649999999⟩ Cash.Proof.eps) q282) (Cash.Proof.node q123 q164)
                                                                      have q285 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q281 q283) (@Cash.Proof.aj ℝ q6 q123 q164) q284
                                                                      have q286 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q260 q277 q285
                                                                      have q287 := @Cash.Proof.left1 ℝ _ q176 q158 q123 Cash.Proof.z q176 q218 (@Cash.Proof.azr ℝ q6 q176)
                                                                      have q288 := @Cash.Proof.cLeaf ℝ q6 q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q289 := @Cash.Proof.both ℝ _ q202 q168 q123 q164 q176 Cash.Proof.z q176 q287 q288 (@Cash.Proof.azr ℝ q6 q176)
                                                                      have q290 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨24174248199807583519, 0, 4166649999999⟩) (⟨0, 24174248199807583519, 4166649999999⟩) rfl
                                                                      have q291 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 697521240241, 83332⟩)
                                                                        (⟨697521240241, 0, 83332⟩) rfl
                                                                      have q292 := Cash.Proof.both _ _ _ _ _ _ _ q56 q166 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q293 := Cash.Proof.both _ _ _ _ _ _ _ q291 q292 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q294 := Cash.Proof.both _ _ _ _ _ _ _ q290 q293 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                      have q295 := Cash.Proof.both _ _ _ _ _ _ _ q294 q289 (@Cash.Proof.azl ℝ q6 q176)
                                                                      have q298 := fun (q1 : ¬q2 ≤ OfScientific.ofScientific 4 true 1 * (q4 * Nat.cast L * rexp (-g))) => have q134 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q133
                                                                        (@Cash.Proof.negLE ℝ _ q2 _ q1) :); have q142 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨5, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q139 q140 q141)
                                                                        (Cash.L.negD _ _ 1 q138 (Cash.L.packD _ _ q134)) :); have q146 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 4⟩) rfl) q145 q142 :); have q154 := (fun
                                                                        (q121 : Cash.L.D (Cash.Proof.node q49 q123) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q47) q147 q150 q152 _ _ _ _ q124
                                                                        (@Cash.L.topD ℝ q6 q149) q146 q121 (@Eq.refl Bool true) :); have q159 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node q157 q158) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q156
                                                                        (Cash.L.refute _ _ q154)) :); have q189 := (Cash.Proof.hadd _ _ _ _ _ q159 (Cash.Proof.heqMul _ _ _ q181 q188) (@Cash.Proof.both ℝ _ q157 q158 q187 q185 _ _ _
                                                                        (@Cash.Proof.aj ℝ _ q157 q187) (@Cash.Proof.right0 ℝ _ q176 q168 q158 _ _ (@Cash.Proof.ajs ℝ _ q158 q176) (@Cash.Proof.aj ℝ _ _ q168)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                        have q199 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q120 q189 (Cash.Proof.both _ _ _ _ _ _ _ q192 q197 q198) :);
                                                                        have q213 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q102 q199 (Cash.Proof.both _ _ _ _ _ _ _ q211 q203 q212) :);
                                                                        have q296 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q213 q286 q295 :); have q297 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q296 q174 :);
                                                                        (Cash.Proof.hfalse q297 :)
                                                                      exact Classical.byContradiction q298)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     let q2 := rexp (-(g + 1))
     let q3 := ∑ i, rexp (-(l.atTok i).t)
     have q4 := @to_charZero _ _ qi2
     let q5 : ℝ := Nat.cast (finrank ℚ K)
     let q6 := q5 * Nat.cast L * rexp (-g)
     let q7 := OfScientific.ofScientific 9 true 1 * q6
     let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q10 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q8 10)
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 9⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 4) (Cash.Proof.invConst _ _ _ q10 q11) q12
     have q14 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (Nat.cast 4) (10 ^ 1)) q13
     have q15 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q15) rfl
     have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAtom ℝ q8 (Nat.cast L)) q16
     have q18 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps)
     have q19 := Cash.Proof.preL q5 _ _ _ 1 (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q18)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 (@Eq.refl Bool true)
     have q21 := Cash.Proof.normMul _ _ _ _ _ q17 (@Cash.Proof.normAtom ℝ q8 (rexp (-g))) q20
     let q22 := Cash.Proof.pre q5 1 (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps))
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 4⟩) (⟨1, 0, 0⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsL ℝ q8 q22) (@Eq.refl Bool true)
     have q24 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q8 4 1) q14) q21 q23
     let q25 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q26 := @Cash.Proof.cLeaf ℝ q8 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q26
     have q28 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 4⟩ q22) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
     have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q24 q27 q28) e
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨1, 0, 9⟩) (⟨9, 0, 9⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 9) (Cash.Proof.invConst _ _ _ q10 q11) q30
     have q32 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (Nat.cast 9) (10 ^ 1)) q31
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 9⟩) (⟨1, 0, 0⟩) (⟨9, 0, 9⟩) (@Cash.Proof.epsL ℝ q8 q22) rfl
     let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
     let q35 := Cash.Proof.leaf ⟨9, 0, 9⟩ q22
     have q36 := @Cash.Proof.normMul ℝ _ (OfScientific.ofScientific 9 true 1) q6 (Cash.Proof.leaf ⟨9, 0, 9⟩ Cash.Proof.eps) q34 q35 (Eq.trans (@Cash.Rules.decimalNeg ℝ q8 9 1) q32) q21 q33
     have q37 := @Cash.Proof.cLeaf ℝ q8 q22 (⟨9, 0, 9⟩) (⟨0, 9, 9⟩) rfl
     let q38 := Cash.Proof.leaf ⟨0, 9, 9⟩ q22
     let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
     let q40 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
     have q42 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.aj ℝ q8 q39 q41)
     have q43 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q39 q41) q38
     have q44 := Cash.Proof.normSub _ _ _ _ _ q42 (@Cash.Proof.normNeg ℝ _ q7 q35 q38 q36 q37) q43
     have q46 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q48 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 2) q47
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q22) (@Eq.refl Bool true)
     let q50 := Cash.Proof.leaf ⟨1, 0, 1⟩ q22
     have q51 := @Cash.Proof.normMul ℝ _ q6 ((2)⁻¹) q34 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q50 q21 q48 q49
     have q52 := @Cash.Proof.cLeaf ℝ q8 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
     have q54 := @Cash.Proof.normNeg ℝ _ q3 q41 q53 (@Cash.Proof.normAtom ℝ q8 q3) q52
     have q55 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 q6 2) q51) q54 (@Cash.Proof.aj ℝ q8 q50 q53)
     have q56 := @Layout.Valid.budget _ _ qi2 _ _ _ _ _ _ _ _ _ _ _ _ _ valid
     have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 q56
     have q58 := @Cash.Proof.aLeaf ℝ q8 q22 (⟨0, 9, 9⟩) (⟨1, 0, 1⟩) (⟨0, 2, 4⟩) rfl
     have q59 := @Cash.Proof.left1 ℝ _ q39 q41 q53 Cash.Proof.z q39 q52 (@Cash.Proof.azr ℝ q8 q39)
     have q60 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 2, 4⟩ q22) q39
     have q63 := fun (q1 : ¬q2 + q3 ≤ q7) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (@Cash.Proof.negLE ℝ _ _ q7 q1) :); have q61 := (Cash.Proof.hadd _ _ _ _ _ q45 q57 (Cash.Proof.both _ _ _ _ _ _ _ q58 q59 q60) :);
       have q62 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q61 (@Cash.Proof.both ℝ _ _ _ _ q39 _ _ _ (@Cash.Proof.cLeaf ℝ _ q22 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q25 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q62 :)
     exact Classical.byContradiction q63)
  rintro U ⟨⟨p,wp,h⟩,k⟩
  choose y wy hy using k
  choose z wz eq using assemble valid dta p wp y wy
  refine ⟨z,wz,fun w hw => combine valid dta w (h w hw)
    (fun j => hy j w hw) (z := fun t => w.oe (z t)) ?_⟩
  intro t
  simp only [Watch.oe,eq,map_add,map_smul,map_sum]

end Lane
end OAI.NumberTheory.RankCircuits.Sharp
