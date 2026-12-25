-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Tags
public import OAI.NumberTheory.RankCircuits.Sharp.Test.DepthGauge
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Lane

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open NumberField Encoder Real

namespace Radio

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {p : Nat.Primes} {α : Type} [Finite α]
  (u : Radio K S p α)

variable {I J : Type}

/-- A signal is routed from payloads and sensors if any tracker
on these inputs *at required slices* succeeds on the output.
A sensor slice is usable when

* if output slice in tag band, this slice in sensor band;
* in soft mode, sensor price (mass × frequency) is covered
  by one token's share.

`c` is the base band used to set an output depth target
(not necessarily the band b for tagging). -/
structure Routed (soft : Bool) (m L : ℕ) (a : ℝ) (b c : Band) (ε : ℝ)
    (msg : J → α → 𝓞 K) (band : I → Band) (x : I → α → 𝓞 K)
    (y : α → 𝓞 K) : Prop where
  scale : Scale m L a
  slack : 0 ≤ ε
  track (T : u.R.Track) (o : u.R.Point) :
    (∀ j, T.On 0 (u.hear (msg j))) →
    (∀ i (s : u.R.Point),
      (o.r ∈ b.scale L → s.r ∈ band i) →
      (soft = true → s.r * (a*(band i).mu) ≤ (o.r/L) * (a*c.mu+ε)) →
      T.port 1 s.r (s.e (u.hear (x i)))) →
    T.port m o.r (o.e (u.hear y))

namespace Routed

variable {u} {soft : Bool} {m L : ℕ} {a ε : ℝ} {b c : Band}
    {msg : J → α → 𝓞 K} {band : I → Band}
    {x : I → α → 𝓞 K} {y : α → 𝓞 K}

lemma tag [PrismAPI] (r : u.Routed soft m L a b c ε msg band x y)
    {v : FinEmb K p} (hx : ∀ i, u.Tagged v (band i) 1 (x i)) :
    u.Tagged v (b.scale L) m y := by
  intro o lo hi
  refine r.track (u.tagTrack v) _ (fun _ _ => u.tag_free ..) ?_
  intro i s where_ _
  obtain ⟨l,h⟩ := where_ ⟨lo,hi⟩
  exact hx i s l h

lemma paid (r : u.Routed soft m L a b c ε msg band x y)
    (hs : soft = true) {σ : ℝ} (hσ : 0 ≤ σ) (D anchor : ℝ)
    (hp : ∀ j, u.Paid (σ*D - anchor) (msg j))
    (hx : ∀ i, u.Paid (σ*(D - a*(band i).mu) - anchor) (x i)) :
    u.Paid (σ*(D - (rate m L a c + ε)) - anchor) y := by
  intro o
  let fee := σ * ((o.r/L) * (a*c.mu+ε))
  have done := r.track (u.depthTrack (σ*D-anchor) fee) o
  dsimp only [depthTrack] at done
  refine u.depth_mono ?_ (done ?_ ?_)
  · have hm : (m:ℝ)/L ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 qi2 qi3 qi4
                                 have q2 := @scale _ _ qi2 qi3 _ _ _ qi4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ r
                                 let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                 have q4 := @Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge m L (Scale.lower q2)
                                 have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast m)) q5
                                 have q7 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))
                                 have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast L)) q6 q7
                                 have q11 := fun (q9 : @LT.lt ℝ _ 0 ((Nat.cast L)⁻¹)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                   (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q9
                                 have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast L)) q13
                                 let q15 : ℝ := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps)
                                 have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q14 (@Cash.Proof.azl ℝ q3 q15)
                                 have q18 := fun (q12 : @LE.le ℝ _ (Nat.cast L) 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 q12
                                 have q19 := And.right (@Cash.Rules.inv_rule ℝ q3 (Nat.cast L))
                                 have q21 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                 have q22 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q3) (@Cash.Proof.normOne ℝ q3) q21
                                 have q23 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q24 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q22 q23
                                 have q25 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                 have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast m)) q24 q25
                                 have q27 := @Cash.Proof.sendGap ℝ q3 ℕ (Cash.embeddingNat ℝ) 0 m rfl (Scale.pos q2)
                                 have q28 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ _ _ rfl) (Cash.Proof.certify _ _ _ _ q8 q4) (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                   (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (Cash.Proof.certify _ _ _ _ q26 q27) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q23 (@Cash.Proof.azl ℝ _ _))
                                   (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                 have q29 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q31 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.ge q15) => have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q28 q29 :); (Cash.Proof.hfalse q30 :)
                                 have q32 := Or.resolve_right (Or.imp q11 q18 (And.left (And.right q19))) q31
                                 have q33 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Nat.cast L)⁻¹ 1 Cash.Proof.eps)
                                 have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast L) _ _ _ 1 q33) rfl
                                 have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q33) rfl
                                 have q36 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre (Nat.cast L)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast m) 1
                                   (Cash.Proof.pre (Nat.cast L)⁻¹ 1 Cash.Proof.eps)))
                                 have q37 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q8 q4) q32 (Cash.Proof.mulL _ _ _ _ _ _ q34 q35 q36)
                                 have q40 := fun (q38 : @Eq ℝ (Nat.cast L) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q38
                                 have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast L)) (@Cash.Proof.normAtom ℝ q3 ((Nat.cast L)⁻¹)) q34
                                 have q43 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre (Nat.cast L)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q44 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 (Cash.Proof.pre (Nat.cast L)⁻¹ 1 Cash.Proof.eps)))
                                 have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q42 q43) q44
                                 have q47 := fun (q41 : HMul.hMul (α := ℝ) (Nat.cast L) (Nat.cast L)⁻¹ = OfNat.ofNat (nat_lit 1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q45 q41
                                 have q48 := Or.imp q40 q47 (And.right (And.right (And.right q19)))
                                 have q51 := fun (q49 : Cash.Proof.Holds Cash.Proof.Kind.eq q15) => have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q28 q29 :); (Cash.Proof.hfalse q50 :)
                                 have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q23
                                 have q53 := @Cash.Rules.div_rule ℝ q3 (Nat.cast m) (Nat.cast L)
                                 have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q33) rfl
                                 have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast m)) (@Cash.Proof.normAtom ℝ q3 ((Nat.cast L)⁻¹)) q54
                                 have q56 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (Nat.cast L)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                 have q57 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q53 q55) q52 q56
                                 have q61 := fun (q1 : ¬HDiv.hDiv (α := ℝ) (Nat.cast m) (Nat.cast L) ≤ OfNat.ofNat (nat_lit 1)) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 (Cash.Proof.negLE _ _ _ q1) :);
                                   have q59 := (Cash.Proof.hadd _ _ _ _ _ (Or.resolve_left q48 q51) q58 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q23 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                   have q60 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q37 q59 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q43 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                                   (Cash.Proof.hfalse q60 :)
                                 exact Classical.byContradiction q61)
    dsimp [rate, fee]
    have hn : 0 ≤ σ * o.r * ε := mul_nonneg (mul_nonneg hσ o.pos.le) r.slack
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
     have q3 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q2 hm hn
     have q7 := fun (q1 : ¬o.r * (σ * (D - (Nat.cast m / Nat.cast L * (a * Band.mu c) + ε)) - anchor) ≤ o.r * (σ * D - anchor) - Nat.cast m * (σ * (o.r / Nat.cast L * (a * Band.mu c + ε)))) =>
       have q4 : ((σ * o.r * ε * (Nat.cast m / Nat.cast L)) : ℝ) ≤ (σ * o.r * ε * 1) := (q3 :);
       have q5 : ((o.r * (σ * D - anchor) - Nat.cast m * (σ * (o.r / Nat.cast L * (a * Band.mu c + ε)))) : ℝ) < (o.r * (σ * (D - (Nat.cast m / Nat.cast L * (a * Band.mu c) + ε)) - anchor)) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination q4 + q5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q7)
  · intro j s
    simpa using hp j s
  · intro i s _ cost
    refine u.depth_mono ?_ (hx i s)
    dsimp [fee]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _
     have q5 := fun (q1 : ¬s.r * (σ * D - anchor) - Nat.cast 1 * (σ * (o.r / Nat.cast L * (a * Band.mu c + ε))) ≤ s.r * (σ * (D - a * Band.mu (band i)) - anchor)) =>
       have q2 : ((s.r * (a * Band.mu (band i))) : ℝ) ≤ (o.r / Nat.cast L * (a * Band.mu c + ε)) := ((cost hs) :);
       have q3 : ((s.r * (σ * (D - a * Band.mu (band i)) - anchor)) : ℝ) < (s.r * (σ * D - anchor) - Nat.cast 1 * (σ * (o.r / Nat.cast L * (a * Band.mu c + ε)))) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr hσ) (sub_nonneg.mpr q2)) + q3 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q5)

/-- Convert a window around the scaled frequency into routing
conditions. -/
lemma routing {slot δ s o : ℝ} {k : Band} (hl : 0 < L)
    (ho : 0 < o) (hs : 0 < s)
    (h : |log s - (log o - log L + log slot)| ≤ δ)
    (supply : ∀ w, 0 < w → |log w - log slot| ≤ δ →
      (b.scale w).Inside k ∧ (soft = true → w * (a*k.mu) ≤ a*c.mu + ε)) :
    (o ∈ b.scale L → s ∈ k) ∧
    (soft = true → s * (a*k.mu) ≤ o/L * (a*c.mu + ε)) := by
  let w := s / (o/L)
  have hw : 0 < w := by unfold w; positivity
  have e : w * (o/L) = s := div_mul_cancel₀ _ (by positivity)
  obtain ⟨inside,g⟩ := supply w hw (by dsimp [w]; (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := o / Nat.cast L
                                                   let q3 := log (s / q2)
                                                   let q4 := q3 - log slot
                                                   let q5 := |q4|
                                                   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   let q7 := log s - (log o - log (Nat.cast L) + log slot)
                                                   let q8 := |q7|
                                                   let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                                   have q10 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q8) q10
                                                   let q12 := Cash.Proof.pre δ 1 Cash.Proof.eps
                                                   let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                   have q14 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q13
                                                   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 δ) q11 q14
                                                   have q16 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ q15 h
                                                   have q17 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q18 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q20 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q21 := Cash.Proof.both _ _ _ _ _ _ _ q10 q20 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q22 := Cash.L.negD _ _ 6 q21 (Cash.L.negD _ _ 5 q19 (Cash.L.packD _ _ q16))
                                                   have q23 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)) Cash.Proof.Kind.ge q22
                                                   let q25 := Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps
                                                   let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                                                   let q27 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                   let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
                                                   let q29 := Cash.Proof.pre (log s) 1 Cash.Proof.eps
                                                   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                                   let q31 := Cash.Proof.node q26 (Cash.Proof.node q28 q30)
                                                   have q32 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 s) (@Cash.Proof.normAtom ℝ q6 (log s))
                                                   have q33 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Nat.cast L)⁻¹ 1 Cash.Proof.eps)
                                                   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL o _ _ _ 1 q33) rfl
                                                   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 o) (@Cash.Proof.normAtom ℝ q6 ((Nat.cast L)⁻¹)) q34
                                                   have q36 := Eq.trans (@Cash.Rules.div_rule ℝ q6 o (Nat.cast L)) q35
                                                   let q37 := q2⁻¹
                                                   have q38 := Cash.Proof.invOther _ _ _ _ q36 q36 (@Cash.Proof.normAtom ℝ q6 q37)
                                                   have q39 := Cash.L.linkGiven _ _ _ q38 (@Cash.Proof.normAtom ℝ q6 (log q2⁻¹))
                                                   let q40 := Cash.Proof.pre q37 1 Cash.Proof.eps
                                                   have q41 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q40)
                                                   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                                                   have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 s) (@Cash.Proof.normAtom ℝ q6 q37) q42
                                                   have q44 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 s q2) q43) (@Cash.Proof.normAtom ℝ q6 q3)
                                                   have q45 := @Cash.Proof.cLeaf ℝ q6 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q46 := @Cash.Proof.cLeaf ℝ q6 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                                   have q48 := Cash.Proof.left1 _ _ _ _ _ q46 (@Cash.Proof.azr ℝ q6 q47)
                                                   have q49 := Cash.Proof.both _ _ _ _ _ _ _ q45 q48 (@Cash.Proof.azl ℝ q6 q47)
                                                   have q50 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q32 q39 q44 q42 (@Cash.Proof.ajs ℝ q6 q30 q26) q49
                                                   have q51 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 s q2) q43) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                     (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) hw
                                                   have q52 := @Cash.Proof.cLeaf ℝ q6 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q53 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q54 := @Cash.Proof.cLeaf ℝ q6 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q55 := Cash.Proof.both _ _ _ _ _ _ _ q53 q54 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                                                   let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                                                   have q58 := @Cash.Proof.both ℝ _ q26 (Cash.Proof.node q28 q30) q56 (Cash.Proof.node q47 q57) Cash.Proof.z Cash.Proof.z Cash.Proof.z q52 q55 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q60 := fun (q24 : Cash.L.D q31 3) => Cash.L.orClash _ _ _ _ q50 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q51)) (Cash.L.negD _ _ _ q58 q24)
                                                   have q61 := @Cash.L.unpackD ℝ q6 q31 Cash.Proof.Kind.eq (Cash.L.refute _ _ q60)
                                                   let q63 := Cash.Proof.pre (log slot) 1 Cash.Proof.eps
                                                   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                                                   let q65 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                   let q66 := Cash.Proof.node (Cash.Proof.node q64 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)) q28
                                                   have q67 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q4))
                                                   let q69 := |q4|
                                                   have q70 := @Cash.Proof.cLeaf ℝ q6 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log slot)) q70
                                                   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
                                                   have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q71 (@Cash.Proof.ajs ℝ q6 q47 q72)
                                                   have q74 := @Cash.Proof.cLeaf ℝ q6 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q74
                                                   let q76 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
                                                   have q77 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q72 q76) q47
                                                   have q78 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q72 q76) q77
                                                   have q83 := @Cash.Proof.cLeaf ℝ q6 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q84 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q85 := Cash.Proof.both _ _ _ _ _ _ _ q83 q84 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q86 := @Cash.Proof.normNeg ℝ _ q4 (Cash.Proof.node q72 q47) (Cash.Proof.node q64 q28) q73 q85
                                                   let q87 := Cash.Proof.node q64 q76
                                                   have q88 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q64 q76) (@Cash.Proof.aj ℝ q6 q87 q28)
                                                   let q91 := Cash.Proof.node q87 q28
                                                   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q25) (@Eq.refl Bool true)
                                                   have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q27) rfl
                                                   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q29) rfl
                                                   have q95 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ q6 q47 q57)
                                                   have q96 := @Cash.Proof.aj ℝ q6 q56 (Cash.Proof.node q47 q57)
                                                   have q97 := Cash.Proof.heqMul _ _ _ q61 (Cash.Proof.mulL _ _ _ _ _ _ q92 q95 q96)
                                                   have q98 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q2⁻¹)) q52
                                                   let q99 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
                                                   have q100 := @Cash.Proof.cLeaf ℝ q6 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q2)) q100
                                                   let q102 := Cash.Proof.leaf ⟨0, 1, 0⟩ q99
                                                   have q103 := Cash.Proof.normSub _ _ _ _ _ q101 q98 (@Cash.Proof.ajs ℝ q6 q102 q56)
                                                   have q104 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q103 (And.right (And.right (Cash.L.Rules.inv q2)))
                                                   have q105 := @Cash.Proof.cLeaf ℝ q6 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q106 := Cash.Proof.both _ _ _ _ _ _ _ q45 q105 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                                                   have q108 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q26 q107) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q106 (Cash.L.packD _ _ q104))
                                                   have q111 := @Cash.Proof.cLeaf ℝ q6 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q112 := Cash.Proof.right1 _ _ _ _ _ q111 (@Cash.Proof.azr ℝ q6 q107)
                                                   have q113 := Cash.Proof.left1 _ _ _ _ _ q112 (@Cash.Proof.aj ℝ q6 q64 q107)
                                                   let q114 := Cash.Proof.node q64 q107
                                                   have q115 := Cash.Proof.right1 _ _ _ _ _ q113 (@Cash.Proof.aj ℝ q6 q26 q114)
                                                   let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                   have q117 := Cash.Proof.both _ _ _ _ _ _ _ q115 (@Cash.Proof.aj ℝ q6 q28 q116) (@Cash.Proof.aj ℝ _ _ _)
                                                   let q120 := Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps
                                                   have q121 := @Cash.Proof.cLeaf ℝ q6 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q122 := Cash.Proof.both _ _ _ _ _ _ _ q70 q121 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   let q123 := Cash.Proof.pre (log o) 1 Cash.Proof.eps
                                                   have q124 := @Cash.Proof.cLeaf ℝ q6 q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q125 := Cash.Proof.both _ _ _ _ _ _ _ q46 q124 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q17 q125 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q127 := Cash.Proof.both _ _ _ _ _ _ _ q122 q126 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q128 := @Cash.Proof.cLeaf ℝ q6 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q129 := Cash.Proof.both _ _ _ _ _ _ _ q83 q128 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q130 := @Cash.Proof.cLeaf ℝ q6 q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q131 := Cash.Proof.both _ _ _ _ _ _ _ q54 q130 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q132 := Cash.Proof.both _ _ _ _ _ _ _ q10 q131 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q133 := Cash.Proof.both _ _ _ _ _ _ _ q129 q132 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q134 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (log o)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q128) (@Cash.Proof.ajs ℝ _ _ _)
                                                   let q135 := Cash.Proof.leaf ⟨0, 1, 0⟩ q120
                                                   let q136 := Cash.Proof.leaf ⟨1, 0, 0⟩ q123
                                                   have q137 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q64 q135) q136
                                                   have q138 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q135 q64) q137
                                                   have q139 := Cash.Proof.normAdd _ _ _ _ _ q134 (@Cash.Proof.normAtom ℝ q6 (log slot)) q138
                                                   have q140 := Cash.Proof.normNeg _ _ _ q139 (@Cash.Proof.both ℝ _ _ q136 _ _ _ _ _ q122 q124 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
                                                   have q141 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (log s)) q140 (@Cash.Proof.right1 ℝ _ _ _ q30 _ _ (@Cash.Proof.aj ℝ _ q30 _) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q142 := Cash.Proof.normNeg _ _ _ q141 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q129 q131 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
                                                   have q143 := Cash.Proof.normNeg _ _ _ q142 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q122 q125 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
                                                   have q144 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q8) q143 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q145 := @And.right (0 ≤ |q7|) (q7 ≤ |q7| ∧ -q7 ≤ |q7| ∧ (|q7| = q7 ∨ |q7| = -q7)) (@Cash.Rules.abs_rule ℝ q6 q7)
                                                   have q146 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q144 (And.left (And.right q145))
                                                   have q147 := Cash.L.negD _ _ 6 q127 (Cash.L.negD _ _ 5 q133 (Cash.L.packD _ _ q146))
                                                   let q148 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                   have q149 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.node q72 (Cash.Proof.leaf ⟨1, 0, 0⟩ q120)) (Cash.Proof.node q148 (Cash.Proof.node q30 (Cash.Proof.leaf
                                                     ⟨0, 1, 0⟩ q123)))) Cash.Proof.Kind.ge q147
                                                   let q151 := Cash.Proof.pre (log (Nat.cast L)⁻¹) 1 Cash.Proof.eps
                                                   let q152 := Cash.Proof.leaf ⟨0, 1, 0⟩ q151
                                                   let q153 := Cash.Proof.node q107 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q123) q152)
                                                   have q154 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 o) (@Cash.Proof.normAtom ℝ q6 (log o))
                                                   have q155 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q6 ((Nat.cast L)⁻¹)))
                                                     (@Cash.Proof.normAtom ℝ q6 (log (Nat.cast L)⁻¹))
                                                   have q156 := Cash.L.linkGiven _ _ _ q36 (@Cash.Proof.normAtom ℝ q6 (log q2))
                                                   let q157 := Cash.Proof.leaf ⟨1, 0, 0⟩ q151
                                                   have q158 := @Cash.Proof.cLeaf ℝ q6 q151 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q159 := Cash.Proof.both _ _ _ _ _ _ _ q130 q158 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q160 := @Cash.Proof.left1 ℝ _ q107 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q123) q152) (Cash.Proof.node q136 q157) Cash.Proof.z q107 q159 (@Cash.Proof.azr ℝ q6 q107)
                                                   have q161 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q154 q155 q156 q34 (@Cash.Proof.aj ℝ q6 q136 q157) q160
                                                   let q163 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre o 1 (Cash.Proof.pre (Nat.cast L)⁻¹ 1 Cash.Proof.eps))
                                                   have q164 := And.left (And.right (@Cash.Rules.inv_rule ℝ q6 q2))
                                                   have q166 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q167 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q37) q166
                                                   have q168 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                                                   have q169 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q167 q168
                                                   have q172 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q173 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                                                   have q174 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 s) q172 q173
                                                   have q175 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q174 hs
                                                   have q177 := fun (q171 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) 6) => Cash.L.Product.conflict _ _ _ q42 1 _ 1 (Cash.L.packD _ _ q175) q171 (Cash.L.packD _ _ q51) rfl
                                                   have q179 := fun (q165 : q37 ≤ 0) => have q170 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q169 q165 :); have q178 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q170)
                                                     (Cash.L.negD _ _ _ q166 (Cash.L.refute _ _ q177)) :); (Cash.L.botD _ q178 :)
                                                   have q181 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q182 := Cash.Proof.normSub _ _ _ _ _ q36 q181 (@Cash.Proof.azr ℝ q6 q163)
                                                   have q186 := fun (q162 : Cash.L.D q163 6) => have q185 := (fun (q180 : 0 < q2) => have q183 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q182 q180 :);
                                                     have q184 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q183) q162 :); (Cash.L.botD _ q184 :) :); (Or.elim q164 q179 q185 :)
                                                   have q187 := @Cash.L.weaken ℝ _ q163 1 3 rfl (Cash.L.refute _ _ q186)
                                                   have q188 := fun (q150 : Cash.L.D q153 3) => Cash.L.orClash _ _ _ _ q161 q187 q150
                                                   have q189 := @Cash.L.unpackD ℝ q6 q153 Cash.Proof.Kind.eq (Cash.L.refute _ _ q188)
                                                   have q190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q99) rfl
                                                   have q191 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q123) rfl
                                                   have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q151) rfl
                                                   have q193 := Cash.Proof.mulL _ _ _ _ _ _ q191 q192 (@Cash.Proof.aj ℝ q6 q136 q157)
                                                   have q194 := @Cash.Proof.aj ℝ q6 q102 (Cash.Proof.node q136 q157)
                                                   have q195 := Cash.Proof.heqMul _ _ _ q189 (Cash.Proof.mulL _ _ _ _ _ _ q190 q193 q194)
                                                   have q196 := And.right (And.right (Cash.L.Rules.inv (Nat.cast L)))
                                                   have q197 := @Cash.Proof.cLeaf ℝ q6 q151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q198 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (Nat.cast L)⁻¹)) q197
                                                   have q199 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (Nat.cast L))) q128
                                                   have q200 := Cash.Proof.normSub _ _ _ _ _ q199 q198 (@Cash.Proof.aj ℝ q6 q135 q152)
                                                   have q201 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q200 q196
                                                   have q202 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ q135 q152 _ q157 _ _ _ q121 q158 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q201)
                                                   have q203 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q120) q157) Cash.Proof.Kind.eq q202
                                                   have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q120) rfl
                                                   have q205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q151) rfl
                                                   have q206 := Cash.Proof.mulL _ _ _ _ _ _ q204 q205 (@Cash.Proof.aj ℝ q6 q135 q152)
                                                   have q207 := Cash.Proof.hadd _ _ _ _ _ q195 (Cash.Proof.heqMul _ _ _ q203 q206) (@Cash.Proof.both ℝ _ q102 _ q135 q152 _ q136 _ (@Cash.Proof.aj ℝ _ q102 q135)
                                                     (@Cash.Proof.left1 ℝ _ q136 q157 q152 _ q136 q197 (@Cash.Proof.azr ℝ _ q136)) (@Cash.Proof.aj ℝ _ _ q136))
                                                   have q208 := @Cash.Proof.right1 ℝ _ q102 q135 (Cash.Proof.leaf ⟨1, 0, 0⟩ q120) Cash.Proof.z q102 q128 (@Cash.Proof.azr ℝ q6 q102)
                                                   have q209 := Cash.Proof.left1 _ _ _ _ _ q208 (@Cash.Proof.aj ℝ q6 q72 q102)
                                                   have q210 := Cash.Proof.left1 _ _ _ _ _ q130 (@Cash.Proof.azr ℝ q6 q30)
                                                   have q211 := @Cash.Proof.left1 ℝ _ q148 (Cash.Proof.node q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q123)) q136 q30 (Cash.Proof.node q148 q30) q210 (@Cash.Proof.aj ℝ q6 q148 q30)
                                                   let q212 := Cash.Proof.node q72 q102
                                                   have q213 := @Cash.Proof.aj ℝ q6 q212 (Cash.Proof.node q148 q30)
                                                   have q214 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q149 q207 (Cash.Proof.both _ _ _ _ _ _ _ q209 q211 q213)
                                                   have q215 := Cash.Proof.both _ _ _ _ _ _ _ q70 q100 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                   have q216 := Cash.Proof.left0 _ _ _ _ _ q46 (@Cash.Proof.azl ℝ q6 q116)
                                                   have q217 := @Cash.Proof.right1 ℝ _ q148 q30 (Cash.Proof.node q57 q116) q116 (Cash.Proof.node q148 q116) q216 (@Cash.Proof.aj ℝ q6 q148 q116)
                                                   have q218 := Cash.Proof.both _ _ _ _ _ _ _ q215 q217 (@Cash.Proof.azl ℝ q6 (Cash.Proof.node q148 q116))
                                                   have q222 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ q86
                                                     (@Cash.Proof.both ℝ _ q64 q28 q72 q47 _ _ _ q70 q53 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) (@Cash.Proof.right0 ℝ _ q72 q47 _ _ _ (@Cash.Proof.ajs ℝ _ _ q72) (@Cash.Proof.aj ℝ _ _ q47)))
                                                     (And.left q67)
                                                   have q223 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ q47 q87 q28 _ _ _ (@Cash.Proof.both ℝ _ q72 _ q64 q76 _ _ _ q83 q74 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q84
                                                     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q222)
                                                   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q63) rfl
                                                   have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q65) rfl
                                                   have q231 := Cash.Proof.mulL _ _ _ _ _ _ q229 q230 (@Cash.Proof.aj ℝ q6 q72 q76)
                                                   have q234 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q102 _ q76 _ q102 q111 (@Cash.Proof.azr ℝ q6 q102)) (@Cash.Proof.aj ℝ q6 q72 q102)
                                                   have q235 := Cash.Proof.right1 _ _ _ _ _ q234 (@Cash.Proof.aj ℝ q6 q56 q212)
                                                   have q236 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q56 q212) (Cash.Proof.node q47 q116)
                                                   have q237 := Cash.Proof.both _ _ _ _ _ _ _ q235 (@Cash.Proof.aj ℝ q6 q47 q116) q236
                                                   have q240 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q8 q7 q148 _ _ (@Cash.Proof.normAtom ℝ q6 q8) q142 (@Cash.Proof.right1 ℝ _ _ _ q148 _ _
                                                     (@Cash.Proof.aj ℝ _ q148 _) (@Cash.Proof.aj ℝ _ _ _))) (And.left q145)
                                                   have q241 := Cash.Proof.hadd _ _ _ _ _ q189 q203 (@Cash.Proof.both ℝ _ q107 _ _ q157 _ _ _ (@Cash.Proof.aj ℝ _ q107 _) (@Cash.Proof.left1 ℝ _ _ q152 q157 _ _ q158 (@Cash.Proof.azr ℝ _ _))
                                                     (@Cash.Proof.aj ℝ _ _ _))
                                                   have q242 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q107 _ q135 _ q107 q121 (@Cash.Proof.azr ℝ q6 q107)) (@Cash.Proof.aj ℝ q6 q64 q107)
                                                   have q243 := Cash.Proof.left1 _ _ _ _ _ q124 (@Cash.Proof.azr ℝ q6 q57)
                                                   have q244 := @Cash.Proof.left1 ℝ _ q148 (Cash.Proof.node q57 q136) (Cash.Proof.leaf ⟨0, 1, 0⟩ q123) q57 (Cash.Proof.node q148 q57) q243 (@Cash.Proof.aj ℝ q6 q148 q57)
                                                   have q245 := @Cash.Proof.aj ℝ q6 q114 (Cash.Proof.node q148 q57)
                                                   have q246 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q240)) q241 (Cash.Proof.both _ _ _ _ _ _ _ q242 q244 q245)
                                                   have q249 := fun (q1 : ¬q5 ≤ δ) => have q109 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 δ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5)
                                                     (@Cash.Proof.normNeg ℝ _ δ _ _ (@Cash.Proof.normAtom ℝ q6 δ) q18) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q110 := (Cash.Proof.hadd _ _ _ _ _ q108
                                                     (Cash.L.unpackD _ _ (Cash.L.packD _ _ q109)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q26 q107 _ _ _ (@Cash.Proof.aj ℝ _ q107 _) (@Cash.Proof.aj ℝ _ q26 _))
                                                     (@Cash.Proof.aj ℝ _ _ _)) :); have q221 := (fun (q90 : Cash.L.D q91 4) => have q118 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                     (@Cash.L.unpackD ℝ q6 q91 Cash.Proof.Kind.eq q90) q110 q117 :); have q119 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q97 q118 (@Cash.Proof.both ℝ _ q56 _ _ _ q114 _ _
                                                     (@Cash.Proof.right0 ℝ _ q26 q114 q56 _ q114 q45 (@Cash.Proof.azl ℝ _ q114)) (@Cash.Proof.both ℝ _ q47 q57 q28 q116 _ _ _ q84 (@Cash.Proof.aj ℝ _ q57 q116) (@Cash.Proof.azl ℝ _ _))
                                                     (@Cash.Proof.aj ℝ _ q114 _)) :); have q219 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q119 q214 q218 :);
                                                     have q220 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q219 q19 :); (Cash.Proof.hfalse q220 :) :); have q224 := (Cash.L.intersect _ _ 6 (Cash.L.refute _ _ q221) q223 :);
                                                     have q226 := (fun (q82 : q69 = -q4) => have q89 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q86 q75 q88) q82 :); have q225 := (Cash.L.intersect _ 4 _
                                                     (Cash.L.packD _ _ q89) (@Cash.L.weaken ℝ _ q91 2 3 rfl q224) :); (Cash.L.botD _ q225 :) :); have q227 := (fun (q62 : Cash.L.D q66 3) => have q81 := (fun (q68 : q69 = q4) =>
                                                     have q79 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q73 q75 q78) q68 :); have q80 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q79)
                                                     (@Cash.L.negD ℝ _ q66 _ 3 (@Cash.Proof.both ℝ _ _ q28 _ q47 _ _ _ (@Cash.Proof.both ℝ _ q64 _ q72 q76 _ _ _ q70 q74 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q53
                                                     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q62) :); (Cash.L.botD _ q80 :) :); (Or.elim (And.right q67) q81 q226 :) :); have q228 := (@Cash.L.unpackD ℝ q6 q66 Cash.Proof.Kind.eq
                                                     (Cash.L.refute _ _ q227) :); have q232 := (Cash.Proof.heqMul _ _ _ q228 (Cash.Proof.mulL _ _ _ _ _ _ q231 q93 q77) :); have q233 := (Cash.Proof.hadd _ _ _ _ _
                                                     (@Cash.Proof.heqMul ℝ _ _ _ _ q108 (@Cash.Proof.mulL ℝ _ q26 q107 _ q56 q102 _ q92 q190 (@Cash.Proof.aj ℝ _ q56 q102))) (Cash.L.unpackD _ _ (Cash.L.packD _ _ q109))
                                                     (@Cash.Proof.right0 ℝ _ _ q116 _ _ _ (@Cash.Proof.left1 ℝ _ q56 q102 _ _ _ (@Cash.Proof.aj ℝ _ q102 _) (@Cash.Proof.aj ℝ _ q56 _)) (@Cash.Proof.aj ℝ _ _ q116)) :);
                                                     have q238 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q232 q233 q237 :); have q239 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q61 q238 (@Cash.Proof.both ℝ _ q26 _ _ _ q212 _ _
                                                     (@Cash.Proof.right0 ℝ _ q56 q212 q26 _ q212 q52 (@Cash.Proof.azl ℝ _ q212)) (@Cash.Proof.both ℝ _ q28 q30 q47 q116 _ _ _ q53 (@Cash.Proof.aj ℝ _ q30 q116) (@Cash.Proof.azl ℝ _ _))
                                                     (@Cash.Proof.aj ℝ _ q212 _)) :); have q247 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q239 q246 (@Cash.Proof.both ℝ _ q212 _ q114 _ _ _ _
                                                     (@Cash.Proof.both ℝ _ q72 q102 q64 q107 _ _ _ q83 q105 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.right1 ℝ _ q148 q57 _ q116 _ (@Cash.Proof.left0 ℝ _ q30 q116 q57 _ q116 q54
                                                     (@Cash.Proof.azl ℝ q6 q116)) (@Cash.Proof.aj ℝ q6 q148 q116)) (@Cash.Proof.azl ℝ q6 (Cash.Proof.node q148 q116))) :);
                                                     have q248 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q247 q19 :); (Cash.Proof.hfalse q248 :)
                                                   exact Classical.byContradiction q249))
  rw [← e]
  constructor
  · intro hb
    exact inside.subset ((b.mul_mem_scale hw _).mpr
      ((b.mul_mem_scale (by positivity : (0:ℝ) < L) _).mp (by
        rwa [mul_div_cancel₀ o (by positivity)])))
  · intro soft
    rw [mul_comm w, mul_assoc]
    exact mul_le_mul_of_nonneg_left (g soft) (by positivity)

end Routed
end Radio

end OAI.NumberTheory.RankCircuits.Sharp
