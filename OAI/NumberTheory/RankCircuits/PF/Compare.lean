-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Characters

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}


open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice NumberField Filter Topology

def domestic (S K : Type) [Field K] : Submonoid (Goods S K) where
  carrier := {g | ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (T : X → K) (h : T ≠ 0),
    g = pack L h ∧ ∀ x, IsIntegral ℤ (T x)}
  one_mem' := ⟨Unit, inferInstance, .subsingle .., fun _ => 1,
    Function.ne_iff.mpr ⟨(),one_ne_zero⟩,rfl,fun _ => isIntegral_one⟩
  mul_mem' := by
    rintro _ _ ⟨X,_,L,T,h,rfl,ht⟩ ⟨Y,_,M,U,i,rfl,hu⟩
    exact ⟨_,inferInstance,L.prod M,tmul T U,OAI.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero h i,rfl,
      fun x => (ht x.1).mul (hu x.2)⟩

abbrev Domestic (S K : Type) [Field K] := (domestic S K : Type _)

def dpack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0)
    (ht : ∀ x, IsIntegral ℤ (T x)) : Domestic S K :=
  ⟨pack L h,_,Fintype.ofFinite _,L,T,h,rfl,ht⟩


lemma domestic_presentation (g : Domestic S K) :
    ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (T : X → K) (h : T ≠ 0), ∃ ht,
      g = dpack L h ht := by
  obtain ⟨X,_,L,T,h,e,ht⟩ := g.property
  exact ⟨X,inferInstance,L,T,h,ht,Subtype.ext e⟩

namespace Air
variable (a : Air K)

lemma nz {T : X → K} (h : T ≠ 0) : a.σ ∘ T ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact Function.ne_iff.mpr ⟨x,(map_ne_zero a.σ).mpr hx⟩

def embed : Domestic S K →* Goods S a.L :=
  ((Obj.base a.σ).toMonoidHom.comp
    ((goods _ _).subtype.comp (domestic _ _).subtype)).codRestrict (goods ..)
    (fun g => mt (Obj.base_eq_zero _ _).mp g.val.property)

lemma embed_pack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    a.embed (dpack L h ht) = pack L (a.nz h) := rfl

end Air

def bulk : Stock (Domestic S K) →ₗ[ℝ] ℝ := bill (fun x => size x.val)

lemma bulk_nn {x : Stock (Domestic S K)} (hx : 0 ≤ x) : 0 ≤ bulk x :=
  bill_nn hx (fun _ => size_nonneg _)

lemma bulk_pack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    bulk (lot (dpack L h ht)) = fmt X := (bill_lot ..).trans (size_pack L h)


abbrev Temp (P : Market V S) := Set.Icc 0 P.μ

def Market.frozen (P : Market V S) : Temp P := ⟨0,le_rfl,P.μpos.le⟩

def Market.tax (P : Market V S) := 1 + 2*P.m*P.c / (P.μ * log 2)

lemma Market.tax_pos (P : Market V S) : 0 < P.tax := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := P.toTune
   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Tune.mpos V q2)
   have q5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Cash.Rules.natNonneg ℝ q3 q2.c)
   let q6 : ℝ := Nat.cast q2.c
   have q7 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q6 1 Cash.Proof.eps)
   let q8 := q2.m
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q8 _ _ _ 1 q7) rfl
   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q12 := q2.μ * log 2
   let q13 := q12⁻¹
   have q15 := fun (q10 : 0 < q13) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q13 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q13) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.azr ℝ _ _)) q10
   have q17 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2.μ _ _ _ 1 q17) rfl
   have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2.μ) (@Cash.Proof.normAtom ℝ q3 (log 2)) q18
   let q20 := Cash.Proof.pre q2.μ 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   have q21 := @Cash.Proof.cLeaf ℝ q3 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q19 q21) (@Cash.Proof.azl ℝ _ _)
   have q24 := fun (q16 : q12 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 q16
   have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q12))
   have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2.μ) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Tune.μpos V q2)
   have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (log 2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.azr ℝ _ _)) log2pos
   have q29 := @Cash.Proof.cLeaf ℝ q3 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q31 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)) => have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 (Cash.Proof.hmul _ _ _ _ _ q27 q28 q18) q29 :); (Cash.Proof.hfalse q30 :)
   have q32 := Or.resolve_right (Or.imp q15 q24 (And.left q25)) q31
   let q33 := Cash.Proof.pre q13 1 Cash.Proof.eps
   have q34 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q33)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q8 _ _ _ 1 q34) (@Eq.refl Bool true)
   have q36 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q4 q5 q9) q32 q35
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q38 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q37
   have q39 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q8 1 Cash.Proof.eps)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q39 rfl
   have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 q8) q40
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q8 _ _ _ 1 q7) rfl
   have q43 := Cash.Proof.normMul _ _ _ _ _ q41 (@Cash.Proof.normAtom ℝ q3 q6) q42
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q8 _ _ _ 1 q34) rfl
   have q45 := Cash.Proof.normMul _ _ _ _ _ q43 (@Cash.Proof.normAtom ℝ q3 q13) q44
   have q46 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q12) q45) (@Cash.Proof.aj ℝ _ _ _)
   have q47 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q48 := Cash.Proof.pre q8 1 (Cash.Proof.pre q6 1 q33)
   have q49 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q50 := Cash.Proof.both _ _ _ _ _ _ _ q47 q49 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q46 q50) (@Cash.Proof.azl ℝ _ _)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q48) (@Eq.refl Bool true)
   have q55 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
   have q58 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := fun (q1 : ¬0 < tax P) => have q52 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q51 (Cash.Proof.negLT _ _ _ q1) :); have q56 := (Cash.Proof.hmul _ _ _ _ _ q52 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q53 q54 q55) :); have q57 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q38 q56 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ _)) :); have q59 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q36 q57 q58 :); (Cash.Proof.hfalse q59 :)
   exact Classical.byContradiction q60)

namespace Air
variable (a : Air K) (k : Temp P)

lemma bulk_eq (x : Stock (Domestic S K)) :
    bill size (ship a.embed x) = bulk x := by
  rw [bill_ship]
  unfold bulk
  congr 2
  funext g
  obtain ⟨X,_,L,T,h,ht,rfl⟩ := domestic_presentation g
  exact (size_pack L (a.nz h)).trans (size_pack L h).symm

def session : Session P a.L where
  v := a.v
  na := a.na
  k := k
  knn := k.property.1
  kle := k.property.2
  nat := a.nat
  arch := a.arch
  test := a.test

lemma session_k : (a.session k).k = k := rfl

def Q (x : Stock (Domestic S K)) : ℝ :=
  (a.session k).Q (ship a.embed x)

def height : Stock (Domestic S K) →ₗ[ℝ] ℝ :=
  (bill (a.session k).high).comp (ship a.embed)


lemma height_pack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    a.height k (lot (dpack L h ht)) = (a.session k).ht (a.σ ∘ T) := by
  rw [height,LinearMap.comp_apply,ship_lot,bill_lot,embed_pack,Session.high_pack]

def raw (g : Domestic S K) := (a.session k).raw (a.embed g)

variable [Fintype V] [Nonempty V]

lemma raw_pack [Fintype X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    a.raw k (dpack L h ht) = (a.session k).q L (a.σ ∘ T) :=
  (a.session k).raw_pack L (a.nz h)

lemma limit {g : ℕ → Domestic S K} {x} (hg : Rate P g x) :
    Tendsto (fun n => P.ρ n * a.raw k (g n)) P.ultra (𝓝 (a.Q k x)) :=
  (a.session k).limit (hg.map a.embed)

lemma Q_inc {x y : Stock (Domestic S K)} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    k.val * a.height k y ≤ a.Q k (x+y) - a.Q k x ∧
      a.Q k (x+y) - a.Q k x ≤ k.val * a.height k y + P.spread * bulk y := by
  unfold Q
  rw [map_add, ← a.bulk_eq]
  exact (a.session k).Q_inc (ship_nn _ hx) (ship_nn _ hy)


variable [NumberField K]

set_option maxHeartbeats 4000000 in
/-- Each warm query inherits a cold answer by character extension.
Interpolate with direct for large precision. -/
lemma raw_upper (g : Domestic S K) :
    a.raw k g ≤ (cold K).raw P.frozen g + k.val *
      ((a.session k).high (a.embed g) + P.tax * size (a.embed g) + 3 * log 2) := by
  obtain ⟨X,_,L,T,h,ht,rfl⟩ := domestic_presentation g
  rw [raw_pack,raw_pack,embed_pack,size_pack,Session.high_pack]
  let a₀ := cold K
  let s₀ := a₀.session P.frozen
  let q := s₀.q L (a₀.σ ∘ T)
  have zero : s₀.k = 0 := rfl
  have low : -(P.μ * 3 * log 2) ≤ q := by
    have := (s₀.good L (a₀.nz h)).lower (a₀.nz h)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 _ _ _ qqi2
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq5 := @Cash.Proof.normAtom ℝ qq4 ((session a₀ (Market.frozen P)).k)
     have qq6 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (session a₀ (Market.frozen P)).k 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq7 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (session a₀ (Market.frozen P)).k 1 Cash.Proof.eps))
     have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) (Cash.Proof.normNeg _ _ _ qq5 qq6) qq7
     have qq9 := @Cash.Proof.certify _ qq4 Cash.Proof.Kind.eq _ _ _ qq8 zero
     have qq10 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre (session a₀ (Market.frozen P)).k 1 Cash.Proof.eps)
     have qq11 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq10 (@Eq.refl Bool true)
     have qq12 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (Session.ht s₀ (DFunLike.coe a₀.σ ∘ T)) 1 Cash.Proof.eps)
     have qq13 := Cash.Proof.preL ((session a₀ (Market.frozen P)).k) _ _ _ 1 qq12
     have qq14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq13 (@Eq.refl Bool true)
     have qq15 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq9 qq11) qq14
     have qq16 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre P.μ 1 Cash.Proof.eps)
     have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) qq16 rfl
     have qq18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 P.μ) (@Cash.Proof.normNat ℝ qq4 3) qq17
     have qq19 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have qq20 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (Cash.Proof.preL P.μ _ _ _ 1 qq19) rfl
     have qq21 := Cash.Proof.normMul _ _ _ _ _ qq18 (@Cash.Proof.normAtom ℝ qq4 (log 2)) qq20
     have qq22 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre P.μ 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have qq23 := @Cash.Proof.normAtom ℝ qq4 (Session.q s₀ L (DFunLike.coe a₀.σ ∘ T))
     have qq24 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Session.q s₀ L (DFunLike.coe a₀.σ ∘ T)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq25 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre P.μ 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Session.q s₀ L (DFunLike.coe a₀.σ ∘ T)) 1 Cash.Proof.eps))
     have qq26 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq21 qq22) (Cash.Proof.normNeg _ _ _ qq23 qq24) qq25
     have qq28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ qq5 (@Cash.Proof.normAtom ℝ _ _) qq14) (Cash.Proof.normNeg _ _ _ qq21 qq22) (@Cash.Proof.ajs ℝ _ _ _)
     have qq29 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre P.μ 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
     have qq30 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (session a₀ (Market.frozen P)).k 1 (Cash.Proof.pre (Session.ht s₀ (DFunLike.coe a₀.σ ∘ T)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq31 := Cash.Proof.both _ _ _ _ _ _ _ qq29 qq30 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq32 := Cash.Proof.normSub _ _ _ _ _ qq23 (Cash.Proof.normNeg _ _ _ qq28 qq31) (@Cash.Proof.ajs ℝ _ _ _)
     have qq33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq32 this
     have qq36 := fun (qq1 : ¬-(P.μ * 3 * log 2) ≤ q) => have qq27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq26 (@Cash.Proof.negLE ℝ _ _ q qq1) :); have qq34 := (Cash.Proof.hadd _ _ _ _ _ qq27 qq33
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq29 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
       have qq35 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq15 qq34 qq30 :); (Cash.Proof.hfalse qq35 :)
     exact Classical.byContradiction qq36)
  let H := (a.session k).ht (a.σ ∘ T)
  change _ ≤ q + k.val * (H + _ + _)
  refine (a.session k).upper (a.nz h) ?_
  intro A M f hf χ β hχ τ
  by_cases tiny : Tiny (reply f χ (a.σ ∘ T)) τ
  · exact .inl tiny
  have fee : 0 ≤ H + β + τ*log 2 + fmt X := Session.fee (a.nz h) hf hχ tiny

  obtain ⟨ψ,hψ⟩ := extend_character a₀.σ.toAddMonoidHom (χ.comp a.σ.toAddMonoidHom)
    (fun x hx => by rw [(map_eq_zero a₀.σ).mp hx, map_zero])

  rw [session_k]
  let cap := (P.tax - 1) * fmt X + 3 * log 2
  have pos : 0 ≤ k.val := k.property.1
  rcases le_total (τ * log 2) cap with short|long
  · change ∀ x, ψ (a₀.σ x) = χ (a.σ x) at hψ
    have hc := s₀.ask (a₀.nz h) hf (admits_trivial ψ) τ
    rw [show reply f χ (a.σ ∘ T) = reply f ψ (a₀.σ ∘ T) by
      funext; simp [reply,hψ]]
    apply hc.mono
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 _ _ _ qqi2
     let qq2 := Session.q s₀ L (DFunLike.coe a₀.σ ∘ T)
     let qq3 := P.μ * Nat.cast τ * log 2
     let qq4 := k.val
     have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq7) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq9 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 1 Cash.Proof.eps))
     have qq10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) qq8 qq9
     have qq11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq10 pos
     let qq12 := Cash.Proof.pre (fmt X) 1 Cash.Proof.eps
     have qq13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq12) rfl
     have qq14 := Cash.Proof.preL (Market.tax P) _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq12)
     have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq14 rfl
     have qq16 := Cash.Proof.mulL _ _ _ _ _ _ qq13 qq15 (@Cash.Proof.ajs ℝ _ _ _)
     have qq17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _))
       (@Cash.Proof.normAtom ℝ qq7 (fmt X)) qq16
     have qq18 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have qq19 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) qq18 rfl
     have qq20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq7 3) (@Cash.Proof.normAtom ℝ qq7 (log 2)) qq19
     let qq21 := Cash.Proof.pre (Market.tax P) 1 qq12
     let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq21
     have qq23 := @Cash.Proof.ajs ℝ qq7 qq22 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
     let qq24 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) qq22
     have qq25 := @Cash.Proof.aj ℝ qq7 qq24 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)
     have qq26 := Cash.Proof.normAdd _ _ _ _ _ qq17 qq20 (Cash.Proof.left0 _ _ _ _ _ qq23 qq25)
     let qq27 : ℝ := Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps
     have qq28 := Cash.Proof.preR (log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ qq7 qq27)
     have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq28 rfl
     have qq30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Nat.cast τ)) (@Cash.Proof.normAtom ℝ qq7 (log 2)) qq29
     let qq31 := Cash.Proof.pre (log 2) 1 qq27
     have qq32 := @Cash.Proof.cLeaf ℝ qq7 qq31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq33 := Cash.Proof.normSub _ _ _ _ _ qq26 (Cash.Proof.normNeg _ _ _ qq30 qq32) (@Cash.Proof.left1 ℝ _ qq24 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ qq24 _))
     have qq34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq33 short
     have qq35 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have qq36 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) qq35 rfl
     have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq7 qq21) rfl
     have qq38 := Cash.Proof.mulL _ _ _ _ _ _ qq36 qq37 (@Cash.Proof.aj ℝ _ _ _)
     have qq39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq7 qq12) rfl
     have qq40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq7 qq31) (@Eq.refl Bool true)
     let qq41 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq31
     have qq42 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 2⟩ qq12) qq41
     have qq43 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 2⟩ qq21)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 2⟩ qq12) qq41)
     have qq44 := Cash.Proof.mulL _ _ _ _ _ _ qq38 (Cash.Proof.mulL _ _ _ _ _ _ qq39 qq40 qq42) qq43
     have qq45 := Cash.Proof.hmul _ _ _ _ _ qq34 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 2⟩) rfl) qq44
     have qq46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq4 _ _ _ 1 qq18) rfl
     have qq47 := Cash.Proof.preL qq4 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq21)
     have qq48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) qq47 rfl
     let qq49 := Cash.Proof.pre qq4 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     let qq50 := Cash.Proof.pre qq4 1 qq21
     have qq51 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq49) (Cash.Proof.leaf ⟨1, 0, 2⟩ qq50)
     have qq52 := Cash.Proof.preL qq4 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq12)
     have qq53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 2⟩) (⟨0, 1, 2⟩) qq52 rfl
     have qq54 := @Cash.Proof.preL ℝ _ qq4 Cash.Proof.eps qq31 qq31 1 (@Cash.Proof.epsL ℝ qq7 qq31)
     have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 2⟩) (⟨0, 1, 2⟩) qq54 (@Eq.refl Bool true)
     let qq56 := Cash.Proof.pre qq4 1 qq12
     let qq57 := Cash.Proof.pre qq4 1 qq31
     have qq58 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 2⟩ qq56) (Cash.Proof.leaf ⟨0, 1, 2⟩ qq57)
     have qq59 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq46 qq48 qq51) (Cash.Proof.mulR _ _ _ _ _ _ qq53 qq55 qq58) (@Cash.Proof.aj ℝ _ _ _)
     have qq60 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ qq11 qq45 qq59
     have qq61 := Cash.Proof.preL P.μ _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq27)
     have qq62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq61 rfl
     have qq63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 P.μ) (@Cash.Proof.normAtom ℝ qq7 (Nat.cast τ)) qq62
     let qq64 := Cash.Proof.pre P.μ 1 qq27
     have qq65 := Cash.Proof.preR (log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ qq7 qq64)
     have qq66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq65 (@Eq.refl Bool true)
     have qq67 := Cash.Proof.normMul _ _ _ _ _ qq63 (@Cash.Proof.normAtom ℝ qq7 (log 2)) qq66
     have qq68 := @Cash.Proof.normAtom ℝ qq7 ((session a₀ (Market.frozen P)).k)
     have qq69 := Cash.Proof.normMul _ _ _ _ _ qq68 (@Cash.Proof.normZero ℝ qq7) (@Cash.Proof.mzr ℝ _ _)
     let qq70 := Cash.Proof.pre qq2 1 Cash.Proof.eps
     let qq71 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq70
     have qq72 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq69 (@Cash.Proof.azr ℝ qq7 qq71)
     let qq73 := Cash.Proof.pre (log 2) 1 qq64
     let qq74 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq73
     have qq75 := Cash.Proof.normAdd _ _ _ _ _ qq72 qq67 (@Cash.Proof.ajs ℝ qq7 qq71 qq74)
     have qq76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Market.tax P)) (@Cash.Proof.normAtom ℝ qq7 (fmt X)) qq15
     let qq77 := Session.ht (session a k) (DFunLike.coe a.σ ∘ T)
     let qq78 := Cash.Proof.pre qq77 1 Cash.Proof.eps
     let qq79 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq78
     have qq80 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq77) qq76 (@Cash.Proof.aj ℝ qq7 qq79 qq22)
     have qq81 := @Cash.Proof.left1 ℝ _ qq79 qq22 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) qq24 (Cash.Proof.node qq79 qq24) qq23 (@Cash.Proof.aj ℝ qq7 qq79 qq24)
     have qq82 := @Cash.Proof.preL ℝ _ qq4 Cash.Proof.eps qq78 qq78 1 (@Cash.Proof.epsL ℝ qq7 qq78)
     have qq83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq82 (@Eq.refl Bool true)
     have qq84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (Cash.Proof.preL qq4 _ _ _ 1 qq18) rfl
     have qq85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq47 rfl
     let qq86 := Cash.Proof.leaf ⟨3, 0, 0⟩ qq49
     let qq87 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq50
     have qq88 := Cash.Proof.mulR _ _ _ _ _ _ qq84 qq85 (@Cash.Proof.aj ℝ qq7 qq86 qq87)
     let qq89 := Cash.Proof.pre qq4 1 qq78
     let qq90 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq89
     have qq91 := @Cash.Proof.ajs ℝ qq7 qq90 (Cash.Proof.node qq86 qq87)
     have qq92 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) (Cash.Proof.normAdd _ _ _ _ _ qq80 qq20 qq81) (Cash.Proof.mulR _ _ _ _ _ _ qq83 qq88 qq91)
     have qq93 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq92 (@Cash.Proof.ajs ℝ _ qq71 _)
     have qq94 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre β 1 Cash.Proof.eps)
     have qq95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq4 _ _ _ 1 qq94) rfl
     have qq96 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) (@Cash.Proof.normAtom ℝ qq7 β) qq95
     have qq97 := Cash.Proof.normAdd _ _ _ _ _ qq93 qq96 (@Cash.Proof.left1 ℝ _ _ qq71 _ _ _ (@Cash.Proof.ajs ℝ _ qq71 _) (@Cash.Proof.aj ℝ _ _ _))
     let qq98 := Cash.Proof.node qq87 qq74
     have qq99 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq87 qq74) (@Cash.Proof.aj ℝ qq7 qq86 qq98)
     let qq100 := Cash.Proof.node qq86 qq98
     have qq101 := Cash.Proof.left0 _ _ _ _ _ qq99 (@Cash.Proof.aj ℝ qq7 qq100 qq90)
     let qq102 := Cash.Proof.pre qq4 1 (Cash.Proof.pre β 1 Cash.Proof.eps)
     let qq103 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq102
     have qq104 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq100 qq90) (Cash.Proof.node qq103 qq71)
     have qq105 := Cash.Proof.normAdd _ _ _ _ _ qq97 qq67 (Cash.Proof.left0 _ _ _ _ _ qq101 qq104)
     have qq106 := @Cash.Proof.cLeaf ℝ qq7 qq89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq107 := @Cash.Proof.cLeaf ℝ qq7 qq49 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have qq108 := @Cash.Proof.cLeaf ℝ qq7 qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq109 := @Cash.Proof.cLeaf ℝ qq7 qq73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq110 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq50
     let qq111 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq73
     have qq112 := @Cash.Proof.both ℝ _ qq87 qq74 qq110 qq111 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq108 qq109 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq113 := Cash.Proof.both _ _ _ _ _ _ _ qq107 qq112 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq114 := Cash.Proof.both _ _ _ _ _ _ _ qq113 qq106 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq115 := @Cash.Proof.cLeaf ℝ qq7 qq102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq116 := @Cash.Proof.cLeaf ℝ qq7 qq70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq117 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq102
     let qq118 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq70
     have qq119 := @Cash.Proof.both ℝ _ qq103 qq71 qq117 qq118 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq115 qq116 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq120 := Cash.Proof.both _ _ _ _ _ _ _ qq114 qq119 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq121 := @Cash.Proof.right1 ℝ _ qq110 qq111 qq74 Cash.Proof.z qq110 qq109 (@Cash.Proof.azr ℝ qq7 qq110)
     let qq122 := Cash.Proof.leaf ⟨0, 3, 0⟩ qq49
     have qq123 := Cash.Proof.right1 _ _ _ _ _ qq121 (@Cash.Proof.aj ℝ qq7 qq122 qq110)
     let qq124 := Cash.Proof.node qq122 qq110
     let qq125 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq89
     have qq126 := Cash.Proof.right0 _ _ _ _ _ qq123 (@Cash.Proof.aj ℝ qq7 qq124 qq125)
     have qq127 := @Cash.Proof.right1 ℝ _ qq117 qq118 qq71 Cash.Proof.z qq117 qq116 (@Cash.Proof.azr ℝ qq7 qq117)
     have qq128 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq124 qq125) qq117
     have qq129 := Cash.Proof.normSub _ _ _ _ _ qq75 (Cash.Proof.normNeg _ _ _ qq105 qq120) (Cash.Proof.both _ _ _ _ _ _ _ qq126 qq127 qq128)
     have qq131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq7 qq89) (@Eq.refl Bool true)
     have qq132 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq49) (@Eq.refl Bool true)
     have qq133 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq7 qq50) (@Eq.refl Bool true)
     let qq134 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq49
     let qq135 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq50
     have qq136 := Cash.Proof.mulL _ _ _ _ _ _ qq132 qq133 (@Cash.Proof.aj ℝ qq7 qq134 qq135)
     have qq137 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq134 qq135) (Cash.Proof.leaf ⟨0, 1, 2⟩ qq89)
     have qq138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq7 qq102) rfl
     have qq139 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq136 qq131 qq137) qq138 (@Cash.Proof.aj ℝ _ _ _)
     have qq141 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ qq77 β qq79 _ _ (@Cash.Proof.normAtom ℝ qq7 qq77) (@Cash.Proof.normAtom ℝ qq7 β) (@Cash.Proof.aj ℝ _ qq79 _)) qq30
       (@Cash.Proof.left1 ℝ _ qq79 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ qq79 _))) (@Cash.Proof.normAtom ℝ qq7 (fmt X)) (@Cash.Proof.left1 ℝ _ qq79 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ qq79 _))
     have qq142 := Cash.Proof.normSub _ _ _ _ _ qq141 qq8 (@Cash.Proof.azr ℝ _ _)
     have qq143 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq142 fee
     have qq144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq52 rfl
     have qq145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 rfl
     let qq146 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq56
     let qq147 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq57
     have qq148 := Cash.Proof.mulR _ _ _ _ _ _ qq144 qq145 (@Cash.Proof.ajs ℝ qq7 qq146 qq147)
     let qq149 := Cash.Proof.node qq147 qq146
     have qq150 := Cash.Proof.mulR _ _ _ _ _ _ qq95 qq148 (@Cash.Proof.aj ℝ qq7 qq103 qq149)
     have qq151 := @Cash.Proof.aj ℝ qq7 qq90 (Cash.Proof.node qq103 qq149)
     have qq152 := Cash.Proof.hmul _ _ _ _ _ qq11 qq143 (Cash.Proof.mulR _ _ _ _ _ _ qq83 qq150 qq151)
     have qq153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq7 qq89) rfl
     have qq154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq7 qq102) rfl
     have qq155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq7 qq57) (@Eq.refl Bool true)
     have qq156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq7 qq56) rfl
     let qq157 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq57
     let qq158 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq56
     have qq159 := Cash.Proof.mulL _ _ _ _ _ _ qq155 qq156 (@Cash.Proof.aj ℝ qq7 qq157 qq158)
     let qq160 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq102
     let qq161 := Cash.Proof.node qq157 qq158
     have qq162 := Cash.Proof.mulL _ _ _ _ _ _ qq154 qq159 (@Cash.Proof.aj ℝ qq7 qq160 qq161)
     have qq163 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 2⟩ qq89) (Cash.Proof.node qq160 qq161)
     have qq164 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq152 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq153 qq162 qq163)
     have qq167 := fun (qq1 : ¬qq2 + s₀.k * 0 + qq3 ≤ q + qq4 * (H + Market.tax P * fmt X + 3 * log 2) + qq4 * β + qq3) => have qq130 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq129 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
       have qq140 := (Cash.Proof.hmul _ _ _ _ _ qq130 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 2⟩) rfl) qq139 :); have qq165 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq140 qq164 (@Cash.Proof.both ℝ _ _ _ _ _ _ qq161 _
       (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq89 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right0 ℝ _ qq160 qq161 _ _ qq161 (@Cash.Proof.cLeaf ℝ _ qq102 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ _ qq161)) (@Cash.Proof.aj ℝ _ _ qq161)) :); have qq166 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq60 qq165 (@Cash.Proof.both ℝ _ _ _ _ qq161 _ _ _ (@Cash.Proof.both ℝ _ _ _ qq134 qq135 _ _ _
       (@Cash.Proof.cLeaf ℝ _ qq49 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq50 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.Proof.both ℝ _ _ _ qq157 qq158 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq57 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq56 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) :); (Cash.Proof.hfalse qq166 :)
     exact Classical.byContradiction qq167)
  · have hh : P.m * P.c * bits X ≤ P.μ * (cap - 3*log 2) := by
      apply (mul_le_mul_of_nonneg_left (show (bits X : ℝ) ≤ 2*fmt X/log 2 from
        by (set_option backward.isDefEq.respectTransparency false in
            have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
            have qq5 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log 2)) qq5
            have qq7 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
            have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq6 qq7
            have qq10 := fun (qq3 : log 2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq8 qq3
            have qq12 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
            have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (log 2) _ _ _ 1 qq12) rfl
            have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log 2)) (@Cash.Proof.normAtom ℝ qq4 ((log 2)⁻¹)) qq13
            have qq15 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) (Cash.Proof.normNeg _ _ _ qq14 qq15) (@Cash.Proof.aj ℝ _ _ _)
            have qq18 := fun (qq11 : log 2 * (log 2)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq16 qq11
            have qq19 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq4 (log 2)))
            have qq21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log 2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ _ _))
              (@Cash.Proof.azr ℝ _ _)) log2pos
            have qq22 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
            have qq24 := fun (qq20 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq20 qq21 qq22)
            have qq25 := Or.resolve_left (Or.imp qq10 qq18 (And.right (And.right qq19))) qq24
            let qq26 := Cash.Proof.pre (fmt X) 1 Cash.Proof.eps
            have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq26) rfl
            have qq28 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps))
            have qq29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (fmt X) _ _ _ 1 qq28) (@Eq.refl Bool true)
            let qq30 := Cash.Proof.pre (fmt X) 1 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps))
            let qq31 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq30
            have qq32 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq26) qq31
            have qq33 := Cash.Proof.heqMul _ _ _ qq25 (Cash.Proof.mulL _ _ _ _ _ _ qq27 qq29 qq32)
            have qq34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq30) (@Eq.refl Bool true)
            have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq26) rfl
            have qq36 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq30) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq26)
            have qq37 := Cash.Proof.heqMul _ _ _ qq33 (Cash.Proof.mulL _ _ _ _ _ _ qq34 qq35 qq36)
            have qq38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq26) rfl
            have qq39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) (@Cash.Proof.normAtom ℝ qq4 (fmt X)) qq38
            have qq40 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (fmt X) _ _ _ 1 qq12) rfl
            have qq41 := Cash.Proof.normMul _ _ _ _ _ qq39 (@Cash.Proof.normAtom ℝ qq4 ((log 2)⁻¹)) qq40
            have qq42 := Eq.trans (@Cash.Rules.div_rule ℝ qq4 (2 * fmt X) (log 2)) qq41
            let qq43 := Cash.Proof.pre (fmt X) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
            have qq44 := @Cash.Proof.cLeaf ℝ qq4 qq43 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
            have qq45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast (bits X))) (Cash.Proof.normNeg _ _ _ qq42 qq44) (@Cash.Proof.ajs ℝ _ _ _)
            have qq47 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq43) (@Eq.refl Bool true)
            let qq48 : ℝ := Cash.Proof.pre (Nat.cast (bits X)) 1 Cash.Proof.eps
            have qq49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq48) rfl
            have qq50 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq43) (Cash.Proof.leaf ⟨1, 0, 1⟩ qq48)
            have qq52 := Cash.Proof.preR (fmt X) _ _ _ 1 (Cash.Proof.preL (log 2) _ _ _ 1 qq12)
            have qq53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq52 (@Eq.refl Bool true)
            have qq54 := Cash.Proof.preL (log 2) _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq48)
            have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq54 rfl
            let qq56 := Cash.Proof.pre (log 2) 1 qq48
            have qq57 := @Cash.Proof.aj ℝ qq4 qq31 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq56)
            have qq59 := @Cash.Proof.cLeaf ℝ qq4 qq56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have qq60 := Cash.Proof.preR (log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq48)
            have qq61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq60 rfl
            have qq62 := @Cash.Proof.normMul ℝ _ (Nat.cast (bits X)) (log 2) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq48) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq56) (@Cash.Proof.normAtom ℝ qq4
              (Nat.cast (bits X))) (@Cash.Proof.normAtom ℝ qq4 (log 2)) qq61
            have qq63 := Cash.Proof.normSub _ _ _ _ _ qq39 (Cash.Proof.normNeg _ _ _ qq62 qq59) (@Cash.Proof.ajs ℝ _ _ _)
            have qq64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq63 (bits_le X)
            have qq65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq56) (@Eq.refl Bool true)
            have qq66 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq26) rfl
            have qq67 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq56) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq26)
            have qq68 := Cash.Proof.hmul _ _ _ _ _ qq64 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq65 qq66 qq67)
            have qq71 := fun (qq1 : ¬Nat.cast (bits X) ≤ 2 * fmt X / log 2) => have qq46 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq45 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq51 := (Cash.Proof.hmul _ _ _ _ _ qq46
              (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq47 qq49 qq50) :); have qq58 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ qq21 qq51 (Cash.Proof.mulR _ _ _ _ _ _ qq53 qq55 qq57) :);
              have qq69 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq58 qq68 (@Cash.Proof.right0 ℝ _ _ _ _ qq31 _ (@Cash.Proof.left1 ℝ _ qq31 _ _ _ qq31 (@Cash.Proof.cLeaf ℝ _ qq56 _ _ (@Eq.refl Bool true))
              (@Cash.Proof.azr ℝ _ qq31)) (@Cash.Proof.aj ℝ _ qq31 _)) :); have qq70 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq37 qq69 (@Cash.Proof.both ℝ _ _ _ qq31 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq30 _ _ (@Eq.refl Bool true))
              (@Cash.Proof.cLeaf ℝ _ qq26 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq70 :)
            exact Classical.byContradiction qq71)) (show 0 ≤ P.m * P.c from by (set_option backward.isDefEq.respectTransparency false in
                                                                                let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                have qq3 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                  (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Tune.mpos V P.toTune)
                                                                                have qq4 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                  (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ qq2 P.c)
                                                                                have qq5 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (Nat.cast P.c) 1 Cash.Proof.eps)
                                                                                have qq6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 qq5) rfl
                                                                                have qq7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 P.m) (@Cash.Proof.normAtom ℝ qq2 (Nat.cast P.c)) qq6
                                                                                have qq8 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre P.m 1 (Cash.Proof.pre (Nat.cast P.c) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq9 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre P.m 1 (Cash.Proof.pre (Nat.cast P.c) 1 Cash.Proof.eps)))
                                                                                have qq10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) (Cash.Proof.normNeg _ _ _ qq7 qq8) qq9
                                                                                have qq13 := fun (qq1 : ¬0 ≤ P.m * Nat.cast P.c) => have qq11 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq10 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
                                                                                  have qq12 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq3 qq4 qq6) qq11 qq8 :); (Cash.Proof.hfalse qq12 :)
                                                                                exact Classical.byContradiction qq13))).trans
      (set_option backward.isDefEq.respectTransparency false in
       let qq2 := P.m
       let qq3 : ℝ := Nat.cast P.c
       have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let qq5 := P.μ
       have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
       let qq7 := qq5 * (cap - 3 * log 2)
       let qq9 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have qq10 := @Cash.Proof.cLeaf ℝ qq9 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq9 (log 2)) qq10
       have qq12 := @Cash.Proof.azl ℝ qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
       have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq9) qq11 qq12
       have qq15 := fun (qq8 : log 2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq13 qq8
       have qq17 := @Cash.Proof.epsL ℝ qq9 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
       have qq18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (log 2) _ _ _ 1 qq17) rfl
       have qq19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 (log 2)) (@Cash.Proof.normAtom ℝ qq9 ((log 2)⁻¹)) qq18
       have qq20 := @Cash.Proof.cLeaf ℝ qq9 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq9) (Cash.Proof.normNeg _ _ _ qq19 qq20) (@Cash.Proof.aj ℝ _ _ _)
       have qq23 := fun (qq16 : log 2 * (log 2)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq21 qq16
       have qq24 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq9 (log 2)))
       have qq26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 (log 2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq9) (@Cash.Proof.azl ℝ _ _))
         (@Cash.Proof.azr ℝ _ _)) log2pos
       have qq27 := @Cash.Proof.cLeaf ℝ qq9 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq29 := fun (qq25 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq25 qq26 qq27)
       have qq30 := Or.resolve_left (Or.imp qq15 qq23 (And.right (And.right qq24))) qq29
       have qq31 := @Cash.Proof.epsR ℝ qq9 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
       let qq32 := qq5 * log 2
       let qq33 := qq32⁻¹
       have qq34 := Cash.Proof.preR qq33 _ _ _ 1 (Cash.Proof.preR (fmt X) _ _ _ 1 qq31)
       have qq35 := Cash.Proof.preR qq3 _ _ _ 1 (Cash.Proof.preL (log 2) _ _ _ 1 qq34)
       have qq36 := Cash.Proof.preR qq5 _ _ _ 1 (Cash.Proof.preR qq2 _ _ _ 1 qq35)
       have qq37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq36 rfl
       let qq38 := Cash.Proof.pre (fmt X) 1 Cash.Proof.eps
       let qq39 := Cash.Proof.pre qq33 1 qq38
       let qq40 := Cash.Proof.pre qq3 1 qq39
       let qq41 := Cash.Proof.pre qq2 1 qq40
       let qq42 := Cash.Proof.pre qq5 1 qq41
       have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq42) (@Eq.refl Bool true)
       let qq44 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq42
       let qq45 := Cash.Proof.pre (fmt X) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
       let qq46 := Cash.Proof.pre qq33 1 qq45
       let qq47 := Cash.Proof.pre (log 2) 1 qq46
       let qq48 := Cash.Proof.pre qq5 1 (Cash.Proof.pre qq2 1 (Cash.Proof.pre qq3 1 qq47))
       have qq49 := @Cash.Proof.ajs ℝ qq9 qq44 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq48)
       have qq50 := Cash.Proof.heqMul _ _ _ qq30 (Cash.Proof.mulL _ _ _ _ _ _ qq43 qq37 qq49)
       have qq52 := @Cash.Proof.epsL ℝ qq9 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
       have qq53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq5 _ _ _ 1 qq52) rfl
       have qq54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq5) (@Cash.Proof.normAtom ℝ qq9 (log 2)) qq53
       let qq55 := Cash.Proof.pre qq5 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
       have qq56 := @Cash.Proof.cLeaf ℝ qq9 qq55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq9) (Cash.Proof.normNeg _ _ _ qq54 qq56) (@Cash.Proof.azl ℝ _ _)
       have qq59 := fun (qq51 : qq32 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq57 qq51
       let qq61 := Cash.Proof.pre qq33 1 Cash.Proof.eps
       have qq62 := Cash.Proof.preL (log 2) _ _ _ 1 (@Cash.Proof.epsL ℝ qq9 qq61)
       have qq63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq5 _ _ _ 1 qq62) (@Eq.refl Bool true)
       have qq64 := Cash.Proof.normMul _ _ _ _ _ qq54 (@Cash.Proof.normAtom ℝ qq9 qq33) qq63
       let qq65 := Cash.Proof.pre (log 2) 1 qq61
       have qq66 := @Cash.Proof.cLeaf ℝ qq9 (Cash.Proof.pre qq5 1 qq65) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq9) (Cash.Proof.normNeg _ _ _ qq64 qq66) (@Cash.Proof.aj ℝ _ _ _)
       have qq69 := fun (qq60 : qq32 * qq33 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq67 qq60
       have qq70 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq9 qq32))
       have qq72 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq5 _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq9) (@Cash.Proof.azl ℝ _ _))
         (@Cash.Proof.azr ℝ _ _)) (@Tune.μpos V P.toTune)
       have qq73 := @Cash.Proof.cLeaf ℝ qq9 qq55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq75 := fun (qq71 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ qq55)) => have qq74 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq71 (Cash.Proof.hmul _ _ _ _ _ qq72 qq26 qq53) qq73 :);
         (Cash.Proof.hfalse qq74 :)
       have qq76 := Or.resolve_left (Or.imp qq59 qq69 (And.right (And.right qq70))) qq75
       have qq77 := Cash.Proof.preB qq33 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq9 qq38)
       let qq78 := Cash.Proof.pre qq33 2 qq38
       have qq79 := @Cash.Proof.preL ℝ _ (log 2) qq61 qq39 qq78 1 qq77
       have qq80 := Cash.Proof.preR qq2 _ _ _ 1 (Cash.Proof.preR qq3 _ _ _ 1 qq79)
       have qq81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB qq5 _ _ _ 1 1 qq80) rfl
       have qq82 := @Cash.Proof.preL ℝ _ qq33 Cash.Proof.eps qq45 qq45 1 (@Cash.Proof.epsL ℝ qq9 qq45)
       have qq83 := @Cash.Proof.preL ℝ _ (log 2) qq61 qq45 qq46 1 qq82
       have qq84 := Cash.Proof.preR qq2 _ _ _ 1 (@Cash.Proof.preR ℝ _ qq3 qq65 qq45 qq47 1 qq83)
       have qq85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq5 _ _ _ 1 qq84) rfl
       have qq86 := Cash.Proof.mulR _ _ _ _ _ _ qq81 qq85 (@Cash.Proof.ajs ℝ _ _ _)
       let qq87 := Cash.Proof.pre qq2 1 (Cash.Proof.pre qq3 1 qq45)
       have qq88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq87) (@Eq.refl Bool true)
       let qq89 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq87
       have qq90 := Cash.Proof.mulR _ _ _ _ _ _ qq43 qq88 (@Cash.Proof.aj ℝ qq9 qq44 qq89)
       let qq91 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq48
       let qq92 := Cash.Proof.pre qq5 2 (Cash.Proof.pre qq2 1 (Cash.Proof.pre qq3 1 (Cash.Proof.pre (log 2) 1 qq78)))
       let qq93 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq92
       have qq94 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.node qq91 qq44) (Cash.Proof.node qq93 qq89)
       have qq95 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq9 qq44 qq91) (@Cash.Proof.ajs ℝ qq9 qq89 qq93) qq94
       have qq96 := Cash.Proof.heqMul _ _ _ qq76 (Cash.Proof.mulL _ _ _ _ _ _ qq90 qq86 qq95)
       have qq97 := @Cash.Proof.epsL ℝ qq9 (Cash.Proof.pre qq3 1 Cash.Proof.eps)
       have qq98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq97) rfl
       have qq99 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq2) (@Cash.Proof.normAtom ℝ qq9 qq3) qq98
       have qq100 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq38) rfl
       have qq101 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq9 2) (@Cash.Proof.normAtom ℝ qq9 (fmt X)) qq100
       have qq102 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (fmt X) _ _ _ 1 qq17) rfl
       have qq103 := @Cash.Proof.normMul ℝ _ (2 * fmt X) ((log 2)⁻¹) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq38) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq45) qq101 (@Cash.Proof.normAtom ℝ qq9
         ((log 2)⁻¹)) qq102
       have qq104 := Eq.trans (@Cash.Rules.div_rule ℝ qq9 (2 * fmt X) (log 2)) qq103
       have qq105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preL ℝ _ qq2 _ qq45 _ 1 (@Cash.Proof.preL ℝ _ qq3 _ qq45 qq45 1 (@Cash.Proof.epsL ℝ qq9 qq45))) rfl
       have qq106 := @Cash.Proof.epsL ℝ qq9 (Cash.Proof.pre qq2 1 Cash.Proof.eps)
       have qq107 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq106 rfl
       have qq108 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq9 2) (@Cash.Proof.normAtom ℝ qq9 qq2) qq107
       have qq109 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq97) rfl
       have qq110 := Cash.Proof.normMul _ _ _ _ _ qq108 (@Cash.Proof.normAtom ℝ qq9 qq3) qq109
       have qq111 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preL ℝ _ qq2 _ qq61 _ 1 (@Cash.Proof.preL ℝ _ qq3 _ qq61 qq61 1 (@Cash.Proof.epsL ℝ qq9 qq61))) rfl
       have qq112 := Cash.Proof.normMul _ _ _ _ _ qq110 (@Cash.Proof.normAtom ℝ qq9 qq33) qq111
       have qq113 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ qq9) (Eq.trans (@Cash.Rules.div_rule ℝ _ _ qq32) qq112) (@Cash.Proof.aj ℝ _ _ _)
       have qq114 := @Cash.Proof.cLeaf ℝ qq9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq115 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq9) qq114
       have qq116 := Cash.Proof.normSub _ _ _ _ _ qq113 qq115 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ qq114 (@Cash.Proof.azl ℝ _ _))
       have qq117 := Cash.Proof.preL qq33 _ _ _ 1 (@Cash.Proof.epsL ℝ qq9 qq38)
       have qq118 := @Cash.Proof.preL ℝ _ qq2 (Cash.Proof.pre qq3 1 qq61) qq38 qq40 1 (@Cash.Proof.preL ℝ _ qq3 qq61 qq38 qq39 1 qq117)
       have qq119 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq118 (@Eq.refl Bool true)
       have qq120 := Cash.Proof.normMul (Market.tax P - 1) _ _ _ _ qq116 (@Cash.Proof.normAtom ℝ qq9 (fmt X)) qq119
       have qq121 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) qq52 rfl
       have qq122 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq9 3) (@Cash.Proof.normAtom ℝ qq9 (log 2)) qq121
       let qq123 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq41
       have qq124 := @Cash.Proof.aj ℝ qq9 qq123 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
       have qq125 := @Cash.Proof.cLeaf ℝ qq9 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
       have qq126 := @Cash.Proof.left1 ℝ _ qq123 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) Cash.Proof.z qq123 qq125
         (@Cash.Proof.azr ℝ qq9 qq123)
       have qq127 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq120 qq122 qq124) (Cash.Proof.normNeg _ _ _ qq122 qq125) qq126
       have qq128 := @Cash.Proof.preL ℝ _ qq5 Cash.Proof.eps qq41 qq41 1 (@Cash.Proof.epsL ℝ qq9 qq41)
       have qq129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq128 (@Eq.refl Bool true)
       let qq130 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq42
       have qq131 := @Cash.Proof.normMul ℝ _ qq5 (cap - 3 * log 2) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 1 Cash.Proof.eps)) qq123 qq130 (@Cash.Proof.normAtom ℝ qq9 qq5) qq127 qq129
       have qq132 := @Cash.Proof.cLeaf ℝ qq9 qq42 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have qq133 := @Cash.Proof.normNeg ℝ _ qq7 qq130 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq42) qq131 qq132
       have qq134 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq99 qq104 qq105) qq133 (@Cash.Proof.ajs ℝ _ _ _)
       have qq136 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq42) (@Eq.refl Bool true)
       have qq137 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq87) (@Eq.refl Bool true)
       let qq138 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq42
       have qq139 := @Cash.Proof.aj ℝ qq9 qq138 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq87)
       have qq142 := Cash.Proof.heqMul _ _ _ qq76 (@Cash.Proof.mulL ℝ _ _ _ qq44 qq44 qq93 _ qq43 qq81 (@Cash.Proof.aj ℝ _ qq44 qq93))
       have qq143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq42) rfl
       have qq144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq92) (@Eq.refl Bool true)
       have qq145 := @Cash.Proof.aj ℝ qq9 qq138 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq92)
       have qq146 := Cash.Proof.heqMul _ _ _ qq142 (Cash.Proof.mulL _ _ _ _ _ _ qq143 qq144 qq145)
       have qq149 := fun (qq1 : ¬qq2 * qq3 * (2 * fmt X / log 2) ≤ qq7) => have qq135 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq134 (@Cash.Proof.negLE ℝ _ _ qq7 qq1) :); have qq140 := (Cash.Proof.hmul _ _ _ _ _ qq135
         (@Cash.Proof.hpos ℝ qq9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq136 qq137 qq139) :); have qq141 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq96 qq140 (@Cash.Proof.both ℝ _ _ _ qq138 _ qq91 qq93 _
         (@Cash.Proof.left1 ℝ _ qq91 qq44 qq138 _ qq91 (@Cash.Proof.cLeaf ℝ _ qq42 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ qq91)) (@Cash.Proof.left1 ℝ _ qq93 qq89 _ _ qq93 (@Cash.Proof.cLeaf ℝ _ qq87 _ _ (@Eq.refl Bool true))
         (@Cash.Proof.azr ℝ _ qq93)) (@Cash.Proof.aj ℝ _ qq91 qq93)) :); have qq147 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq141 qq146 (@Cash.Proof.both ℝ _ qq91 qq93 qq138 _ _ _ _ (@Cash.Proof.aj ℝ _ qq91 qq138)
         (@Cash.Proof.cLeaf ℝ _ qq92 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have qq148 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq50 qq147 (@Cash.Proof.both ℝ _ _ qq44 qq91 qq138 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq48 _ _
         (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq42 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq148 :)
       exact Classical.byContradiction qq149)
    apply (Session.direct hf χ _ τ).mono
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 _ _ _ qqi2
     let qq2 := P.m
     let qq3 : ℝ := Nat.cast P.c
     let qq4 := qq2 * qq3 * Nat.cast (bits X)
     let qq5 := k.val
     have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq8 := P.μ
     let qq9 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let qq10 : ℝ := Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps
     have qq11 := Cash.Proof.preR (log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ qq9 qq10)
     have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq11 rfl
     have qq13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 (Nat.cast τ)) (@Cash.Proof.normAtom ℝ qq9 (log 2)) qq12
     let qq14 := Cash.Proof.pre (fmt X) 1 Cash.Proof.eps
     have qq15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq14) rfl
     have qq16 := Cash.Proof.preL (Market.tax P) _ _ _ 1 (@Cash.Proof.epsL ℝ qq9 qq14)
     have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
     have qq18 := Cash.Proof.mulL _ _ _ _ _ _ qq15 qq17 (@Cash.Proof.ajs ℝ _ _ _)
     have qq19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _))
       (@Cash.Proof.normAtom ℝ qq9 (fmt X)) qq18
     have qq20 := @Cash.Proof.epsL ℝ qq9 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have qq21 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) qq20 rfl
     have qq22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq9 3) (@Cash.Proof.normAtom ℝ qq9 (log 2)) qq21
     let qq23 := Cash.Proof.pre (Market.tax P) 1 qq14
     let qq24 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq23
     have qq25 := @Cash.Proof.ajs ℝ qq9 qq24 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
     have qq26 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) qq24) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)
     have qq27 := Cash.Proof.normAdd _ _ _ _ _ qq19 qq22 (Cash.Proof.left0 _ _ _ _ _ qq25 qq26)
     have qq28 := @Cash.Proof.cLeaf ℝ qq9 qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq29 := @Cash.Proof.cLeaf ℝ qq9 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have qq30 := @Cash.Proof.cLeaf ℝ qq9 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq31 := Cash.Proof.both _ _ _ _ _ _ _ qq29 qq30 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq32 := Cash.Proof.both _ _ _ _ _ _ _ qq31 qq28 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq33 := Cash.Proof.normSub _ _ _ _ _ qq13 (Cash.Proof.normNeg _ _ _ qq27 qq32) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq33 long
     have qq35 := @Cash.Proof.epsR ℝ qq9 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have qq36 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) qq35 rfl
     have qq37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq23) rfl
     have qq38 := Cash.Proof.mulL _ _ _ _ _ _ qq36 qq37 (@Cash.Proof.aj ℝ _ _ _)
     have qq39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq14) rfl
     let qq40 := Cash.Proof.pre (log 2) 1 qq10
     have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq40) (@Eq.refl Bool true)
     let qq42 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq40
     have qq43 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.leaf ⟨1, 0, 2⟩ qq14) qq42
     have qq44 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 2⟩ qq23)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 2⟩ qq14) qq42)
     have qq45 := Cash.Proof.mulL _ _ _ _ _ _ qq38 (Cash.Proof.mulL _ _ _ _ _ _ qq39 qq41 qq43) qq44
     have qq46 := Cash.Proof.hmul _ _ _ _ _ qq34 (@Cash.Proof.hpos ℝ qq9 (⟨1, 0, 2⟩) rfl) qq45
     have qq47 := And.right (@Subtype.property ℝ (fun x => x ∈ Temp P) k)
     have qq48 := @Cash.Proof.cLeaf ℝ qq9 (Cash.Proof.pre qq5 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq5) qq48
     have qq50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq8) qq49 (@Cash.Proof.ajs ℝ _ _ _)
     have qq51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq50 qq47
     let qq52 := Cash.Proof.pre qq8 1 Cash.Proof.eps
     have qq53 := Cash.Proof.preL (fmt X) _ _ _ 1 (@Cash.Proof.epsL ℝ qq9 qq52)
     have qq54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨1, 0, 0⟩) (⟨0, 1, 2⟩) (Cash.Proof.preL (Market.tax P) _ _ _ 1 qq53) (@Eq.refl Bool true)
     have qq55 := Cash.Proof.preL (log 2) _ _ _ 1 (@Cash.Proof.epsL ℝ qq9 qq52)
     have qq56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq55 rfl
     let qq57 := Cash.Proof.pre (log 2) 1 qq52
     let qq58 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq57
     let qq59 := Cash.Proof.pre (fmt X) 1 qq52
     let qq60 := Cash.Proof.pre (Market.tax P) 1 qq59
     let qq61 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq60
     have qq62 := Cash.Proof.mulL _ _ _ _ _ _ qq56 qq54 (@Cash.Proof.ajs ℝ qq9 qq58 qq61)
     have qq63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qq5 _ _ _ 1 qq35) rfl
     have qq64 := Cash.Proof.preR qq5 _ _ _ 1 (@Cash.Proof.epsR ℝ qq9 qq23)
     have qq65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) qq64 rfl
     let qq66 := Cash.Proof.pre qq5 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     let qq67 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq66
     let qq68 := Cash.Proof.pre qq5 1 qq23
     let qq69 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq68
     have qq70 := Cash.Proof.mulL _ _ _ _ _ _ qq63 qq65 (@Cash.Proof.aj ℝ qq9 qq67 qq69)
     let qq71 := Cash.Proof.node qq61 qq58
     have qq72 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.node qq67 qq69) qq71
     have qq73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) qq53 rfl
     have qq74 := Cash.Proof.preR qq8 _ _ _ 1 (@Cash.Proof.epsR ℝ qq9 qq10)
     have qq75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (Cash.Proof.preL (log 2) _ _ _ 1 qq74) (@Eq.refl Bool true)
     let qq76 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq59
     let qq77 := Cash.Proof.pre qq8 1 qq10
     let qq78 := Cash.Proof.pre (log 2) 1 qq77
     let qq79 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq78
     have qq80 := Cash.Proof.mulL _ _ _ _ _ _ qq73 qq75 (@Cash.Proof.ajs ℝ qq9 qq76 qq79)
     have qq81 := Cash.Proof.preR qq5 _ _ _ 1 (@Cash.Proof.epsR ℝ qq9 qq14)
     have qq82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) (⟨0, 1, 2⟩) qq81 rfl
     have qq83 := Cash.Proof.preR qq5 _ _ _ 1 (@Cash.Proof.epsR ℝ qq9 qq40)
     have qq84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) (⟨0, 1, 2⟩) qq83 rfl
     let qq85 := Cash.Proof.pre qq5 1 qq14
     let qq86 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq85
     let qq87 := Cash.Proof.pre qq5 1 qq40
     let qq88 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq87
     have qq89 := Cash.Proof.mulL _ _ _ _ _ _ qq82 qq84 (@Cash.Proof.ajs ℝ qq9 qq86 qq88)
     let qq90 := Cash.Proof.node qq88 qq86
     have qq91 := @Cash.Proof.ajs ℝ qq9 qq90 (Cash.Proof.node qq79 qq76)
     let qq92 := Cash.Proof.node qq69 qq79
     have qq93 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq9 qq69 qq79) (@Cash.Proof.aj ℝ qq9 qq92 qq76)
     let qq94 := Cash.Proof.node qq92 qq76
     have qq95 := Cash.Proof.left1 _ _ _ _ _ qq93 (@Cash.Proof.aj ℝ qq9 qq67 qq94)
     let qq96 := Cash.Proof.node qq67 qq94
     let qq97 := Cash.Proof.node qq90 qq71
     have qq98 := Cash.Proof.both _ _ _ _ _ _ _ qq95 (@Cash.Proof.ajs ℝ qq9 qq71 qq90) (@Cash.Proof.aj ℝ qq9 qq96 qq97)
     have qq99 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq70 qq62 qq72) (Cash.Proof.mulR _ _ _ _ _ _ qq89 qq80 qq91) qq98
     have qq100 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq46 qq51 qq99
     have qq101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq9) (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq102 := @Cash.Proof.azr ℝ qq9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 1 Cash.Proof.eps))
     have qq103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq5) qq101 qq102
     have qq104 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq103 pos
     let qq105 := Session.ht (session a k) (DFunLike.coe a.σ ∘ T)
     let qq106 := Cash.Proof.pre qq105 1 Cash.Proof.eps
     let qq107 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq106
     let qq108 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre β 1 Cash.Proof.eps)
     have qq109 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq105) (@Cash.Proof.normAtom ℝ qq9 β) (@Cash.Proof.aj ℝ qq9 qq107 qq108)
     let qq110 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
     have qq111 := @Cash.Proof.aj ℝ qq9 qq107 (Cash.Proof.node qq108 qq110)
     have qq112 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq9 qq108 qq110) qq111
     have qq113 := @Cash.Proof.ajs ℝ qq9 qq110 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq14)
     let qq114 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq14) qq110
     have qq115 := Cash.Proof.left1 _ _ _ _ _ qq113 (@Cash.Proof.aj ℝ qq9 qq108 qq114)
     have qq116 := @Cash.Proof.aj ℝ qq9 qq107 (Cash.Proof.node qq108 qq114)
     have qq117 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq109 qq13 qq112) (@Cash.Proof.normAtom ℝ qq9 (fmt X)) (Cash.Proof.left1 _ _ _ _ _ qq115 qq116)
     have qq118 := Cash.Proof.normSub _ _ _ _ _ qq117 qq101 (@Cash.Proof.azr ℝ _ _)
     have qq119 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq118 fee
     have qq120 := @Cash.Proof.epsL ℝ qq9 (Cash.Proof.pre β 1 Cash.Proof.eps)
     have qq121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq5 _ _ _ 1 qq120) rfl
     have qq122 := Cash.Proof.preL qq5 _ _ _ 1 (@Cash.Proof.epsL ℝ qq9 qq14)
     have qq123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq122 rfl
     have qq124 := @Cash.Proof.preL ℝ _ qq5 Cash.Proof.eps qq40 qq40 1 (@Cash.Proof.epsL ℝ qq9 qq40)
     have qq125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq124 (@Eq.refl Bool true)
     let qq126 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq85
     let qq127 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq87
     have qq128 := Cash.Proof.mulR _ _ _ _ _ _ qq123 qq125 (@Cash.Proof.ajs ℝ qq9 qq126 qq127)
     have qq129 := Cash.Proof.mulR _ _ _ _ _ _ qq121 qq128 (@Cash.Proof.aj ℝ _ _ _)
     have qq130 := @Cash.Proof.preL ℝ _ qq5 Cash.Proof.eps qq106 qq106 1 (@Cash.Proof.epsL ℝ qq9 qq106)
     have qq131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq130 (@Eq.refl Bool true)
     let qq132 := Cash.Proof.pre qq5 1 qq106
     let qq133 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq132
     let qq134 := Cash.Proof.pre qq5 1 (Cash.Proof.pre β 1 Cash.Proof.eps)
     let qq135 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq134
     have qq136 := @Cash.Proof.aj ℝ qq9 qq133 (Cash.Proof.node qq135 (Cash.Proof.node qq127 qq126))
     have qq137 := Cash.Proof.hmul _ _ _ _ _ qq104 qq119 (Cash.Proof.mulR _ _ _ _ _ _ qq131 qq129 qq136)
     have qq138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq132) (@Eq.refl Bool true)
     have qq139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq134) rfl
     have qq140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq87) (@Eq.refl Bool true)
     have qq141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq85) rfl
     let qq142 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq87
     let qq143 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq85
     have qq144 := Cash.Proof.mulL _ _ _ _ _ _ qq140 qq141 (@Cash.Proof.aj ℝ qq9 qq142 qq143)
     let qq145 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq134
     let qq146 := Cash.Proof.node qq142 qq143
     have qq147 := Cash.Proof.mulL _ _ _ _ _ _ qq139 qq144 (@Cash.Proof.aj ℝ qq9 qq145 qq146)
     let qq148 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq132
     have qq149 := @Cash.Proof.aj ℝ qq9 qq148 (Cash.Proof.node qq145 qq146)
     have qq150 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq137 (@Cash.Proof.hpos ℝ qq9 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq138 qq147 qq149)
     have qq151 := @Cash.Proof.epsL ℝ qq9 (Cash.Proof.pre qq3 1 Cash.Proof.eps)
     have qq152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq151) rfl
     have qq153 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq2) (@Cash.Proof.normAtom ℝ qq9 qq3) qq152
     have qq154 := @Cash.Proof.epsL ℝ qq9 (Cash.Proof.pre (Nat.cast (bits X)) 1 Cash.Proof.eps)
     have qq155 := Cash.Proof.preL qq2 _ _ _ 1 (Cash.Proof.preL qq3 _ _ _ 1 qq154)
     have qq156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq155 (@Eq.refl Bool true)
     have qq157 := Cash.Proof.normMul _ _ _ _ _ qq153 (@Cash.Proof.normAtom ℝ qq9 (Nat.cast (bits X))) qq156
     have qq158 := @Cash.Proof.normAtom ℝ qq9 (Session.q s₀ L (DFunLike.coe a₀.σ ∘ T))
     have qq159 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ qq105 _ qq107 qq24 _ (@Cash.Proof.normAtom ℝ qq9 qq105) (@Cash.Proof.normMul ℝ _ _ _ _ _ qq24 (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ qq9 (fmt X)) qq17)
       (@Cash.Proof.aj ℝ _ qq107 qq24)) qq22 (@Cash.Proof.left1 ℝ _ qq107 qq24 _ _ _ qq25 (@Cash.Proof.aj ℝ _ qq107 _))
     have qq160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (Cash.Proof.preL qq5 _ _ _ 1 qq20) rfl
     have qq161 := Cash.Proof.preL qq5 _ _ _ 1 (@Cash.Proof.epsL ℝ qq9 qq23)
     have qq162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq161 rfl
     let qq163 := Cash.Proof.leaf ⟨3, 0, 0⟩ qq66
     let qq164 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq68
     have qq165 := Cash.Proof.mulR _ _ _ _ _ _ qq160 qq162 (@Cash.Proof.aj ℝ qq9 qq163 qq164)
     have qq166 := Cash.Proof.mulR _ _ _ _ _ _ qq131 qq165 (@Cash.Proof.ajs ℝ _ qq133 _)
     have qq167 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq5) qq159 qq166
     have qq168 := Cash.Proof.normAdd _ _ _ _ _ qq158 qq167 (@Cash.Proof.ajs ℝ _ _ _)
     have qq169 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq5) (@Cash.Proof.normAtom ℝ qq9 β) qq121
     have qq170 := Cash.Proof.normAdd _ _ _ _ _ qq168 qq169 (@Cash.Proof.left1 ℝ _ _ _ qq135 _ _ (@Cash.Proof.ajs ℝ _ _ qq135) (@Cash.Proof.aj ℝ _ _ _))
     have qq171 := Cash.Proof.preL qq8 _ _ _ 1 (@Cash.Proof.epsL ℝ qq9 qq10)
     have qq172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq171 rfl
     let qq173 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq77
     have qq174 := @Cash.Proof.normMul ℝ _ qq8 (Nat.cast τ) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq52) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10) qq173 (@Cash.Proof.normAtom ℝ qq9 qq8) (@Cash.Proof.normAtom ℝ qq9 (Nat.cast τ)) qq172
     have qq175 := @Cash.Proof.preR ℝ _ (log 2) qq77 Cash.Proof.eps qq77 1 (@Cash.Proof.epsR ℝ qq9 qq77)
     have qq176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq175 (@Eq.refl Bool true)
     let qq177 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq78
     have qq178 := @Cash.Proof.normMul ℝ _ (qq8 * Nat.cast τ) (log 2) qq173 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) qq177 qq174 (@Cash.Proof.normAtom ℝ qq9 (log 2)) qq176
     let qq179 := Cash.Proof.node qq164 qq177
     have qq180 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq9 qq164 qq177) (@Cash.Proof.aj ℝ qq9 qq163 qq179)
     let qq181 := Cash.Proof.node qq163 qq179
     have qq182 := Cash.Proof.left0 _ _ _ _ _ qq180 (@Cash.Proof.aj ℝ qq9 qq181 qq133)
     let qq183 := Cash.Proof.pre (Session.q s₀ L (DFunLike.coe a₀.σ ∘ T)) 1 Cash.Proof.eps
     let qq184 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq183
     have qq185 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.node qq181 qq133) (Cash.Proof.node qq135 qq184)
     have qq186 := Cash.Proof.normAdd _ _ _ _ _ qq170 qq178 (Cash.Proof.left0 _ _ _ _ _ qq182 qq185)
     have qq187 := @Cash.Proof.cLeaf ℝ qq9 qq132 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq188 := @Cash.Proof.cLeaf ℝ qq9 qq66 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have qq189 := @Cash.Proof.cLeaf ℝ qq9 qq68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq190 := @Cash.Proof.cLeaf ℝ qq9 qq78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq191 := @Cash.Proof.both ℝ _ qq164 qq177 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq68) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq78) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq189 qq190 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq192 := Cash.Proof.both _ _ _ _ _ _ _ qq188 qq191 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq193 := Cash.Proof.both _ _ _ _ _ _ _ qq192 qq187 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq194 := @Cash.Proof.cLeaf ℝ qq9 qq134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq195 := @Cash.Proof.cLeaf ℝ qq9 qq183 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq196 := @Cash.Proof.both ℝ _ qq135 qq184 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq134) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq183) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq194 qq195 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq197 := Cash.Proof.both _ _ _ _ _ _ _ qq193 qq196 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq198 := Cash.Proof.normSub _ _ _ _ _ qq157 (Cash.Proof.normNeg _ _ _ qq186 qq197) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have qq200 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq66) (@Eq.refl Bool true)
     have qq201 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq68) (@Eq.refl Bool true)
     have qq202 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq78) (@Eq.refl Bool true)
     let qq203 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq68
     let qq204 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq78
     have qq205 := Cash.Proof.mulL _ _ _ _ _ _ qq201 qq202 (@Cash.Proof.aj ℝ qq9 qq203 qq204)
     let qq206 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq66
     let qq207 := Cash.Proof.node qq203 qq204
     have qq208 := Cash.Proof.mulL _ _ _ _ _ _ qq200 qq205 (@Cash.Proof.aj ℝ qq9 qq206 qq207)
     have qq209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq132) rfl
     let qq210 := Cash.Proof.node qq206 qq207
     let qq211 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq132
     have qq212 := Cash.Proof.mulL _ _ _ _ _ _ qq208 qq209 (@Cash.Proof.aj ℝ qq9 qq210 qq211)
     have qq213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq183) (@Eq.refl Bool true)
     have qq214 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq134) rfl
     let qq215 := Cash.Proof.pre qq2 1 (Cash.Proof.pre qq3 1 (Cash.Proof.pre (Nat.cast (bits X)) 1 Cash.Proof.eps))
     have qq216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq215) (@Eq.refl Bool true)
     let qq217 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq215
     let qq218 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq134
     have qq219 := Cash.Proof.mulL _ _ _ _ _ _ qq216 qq214 (@Cash.Proof.aj ℝ qq9 qq217 qq218)
     let qq220 := Cash.Proof.node qq217 qq218
     let qq221 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq183
     have qq222 := Cash.Proof.mulL _ _ _ _ _ _ qq219 qq213 (@Cash.Proof.aj ℝ qq9 qq220 qq221)
     have qq223 := Cash.Proof.mulL _ _ _ _ _ _ qq212 qq222 (@Cash.Proof.aj ℝ _ _ _)
     have qq225 := @Cash.Proof.cLeaf ℝ qq9 qq132 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
     have qq226 := @Cash.Proof.right1 ℝ _ qq210 qq211 qq148 Cash.Proof.z qq210 qq225 (@Cash.Proof.azr ℝ qq9 qq210)
     have qq227 := @Cash.Proof.cLeaf ℝ qq9 qq134 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
     have qq228 := @Cash.Proof.right1 ℝ _ qq217 qq218 qq145 Cash.Proof.z qq217 qq227 (@Cash.Proof.azr ℝ qq9 qq217)
     let qq229 := Cash.Proof.node qq217 qq146
     have qq230 := @Cash.Proof.left0 ℝ _ qq145 qq146 qq220 qq217 qq229 qq228 (@Cash.Proof.aj ℝ qq9 qq217 qq146)
     have qq231 := Cash.Proof.right0 _ _ _ _ _ qq230 (@Cash.Proof.aj ℝ qq9 qq229 qq221)
     have qq232 := @Cash.Proof.aj ℝ qq9 qq210 (Cash.Proof.node qq229 qq221)
     have qq234 := Cash.Proof.normSub _ _ _ _ _ qq27 (@Cash.Proof.normNeg ℝ _ _ _ _ qq22 qq29) (@Cash.Proof.left0 ℝ _ _ _ _ qq24 _ (@Cash.Proof.left0 ℝ _ _ qq24 _ _ qq24 qq29 (@Cash.Proof.azl ℝ _ qq24)) (@Cash.Proof.aj ℝ _ qq24 _))
     have qq235 := Cash.Proof.preR (fmt X) _ _ _ 1 (@Cash.Proof.epsR ℝ qq9 qq52)
     have qq236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Market.tax P) _ _ _ 1 qq235) (@Eq.refl Bool true)
     have qq237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq235 rfl
     let qq238 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq60
     let qq239 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq59
     have qq240 := Cash.Proof.mulR _ _ _ _ _ _ qq236 qq237 (@Cash.Proof.ajs ℝ qq9 qq238 qq239)
     have qq241 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq8) qq234 qq240
     have qq242 := @Cash.Proof.cLeaf ℝ qq9 qq215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq243 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq215
     have qq244 := @Cash.Proof.normNeg ℝ _ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq215) qq243 qq157 qq242
     have qq245 := @Cash.Proof.aj ℝ qq9 qq239 (Cash.Proof.node qq243 qq238)
     have qq246 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq9 qq238 qq243) qq245
     have qq247 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq241 qq244 qq246) hh
     have qq248 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq59) (@Eq.refl Bool true)
     have qq249 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq215) rfl
     have qq250 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq60) (@Eq.refl Bool true)
     let qq251 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq215
     let qq252 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq60
     have qq253 := Cash.Proof.mulL _ _ _ _ _ _ qq249 qq250 (@Cash.Proof.aj ℝ qq9 qq251 qq252)
     let qq254 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq59
     have qq255 := @Cash.Proof.aj ℝ qq9 qq254 (Cash.Proof.node qq251 qq252)
     have qq256 := Cash.Proof.hmul _ _ _ _ _ qq247 (@Cash.Proof.hpos ℝ qq9 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq248 qq253 qq255)
     have qq257 := @Cash.Proof.cLeaf ℝ qq9 qq57 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have qq258 := Cash.Proof.preR (log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ qq9 qq52)
     have qq259 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) qq258 rfl
     have qq260 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq52) rfl
     have qq261 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq8) (@Cash.Proof.normNat ℝ qq9 3) qq260
     have qq262 := Cash.Proof.normMul _ _ _ _ _ qq261 (@Cash.Proof.normAtom ℝ qq9 (log 2)) qq259
     have qq263 := @Cash.Proof.cLeaf ℝ qq9 qq57 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
     have qq264 := @Cash.Proof.normNeg ℝ _ (-(qq8 * 3 * log 2)) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq57) (Cash.Proof.leaf ⟨3, 0, 0⟩ qq57) (Cash.Proof.normNeg _ _ _ qq262 qq257) qq263
     have qq265 := Cash.Proof.normSub _ _ _ _ _ qq158 qq264 (@Cash.Proof.aj ℝ _ qq184 _)
     have qq266 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq265 low
     have qq267 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq9 qq183) rfl
     have qq268 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq57) (@Eq.refl Bool true)
     let qq269 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq183
     let qq270 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq57
     have qq271 := Cash.Proof.mulL _ _ _ _ _ _ qq267 qq268 (@Cash.Proof.aj ℝ qq9 qq269 qq270)
     have qq272 := Cash.Proof.hmul _ _ _ _ _ qq266 (@Cash.Proof.hpos ℝ qq9 (⟨1, 0, 2⟩) rfl) qq271
     have qq273 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq256 qq272 (@Cash.Proof.left1 ℝ _ qq254 _ _ _ _ (@Cash.Proof.left1 ℝ _ qq251 qq252 _ _ _ (@Cash.Proof.aj ℝ _ qq252 _) (@Cash.Proof.aj ℝ _ qq251 _))
       (@Cash.Proof.aj ℝ _ qq254 _))
     have qq274 := @Cash.Proof.cLeaf ℝ qq9 qq215 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
     have qq275 := @Cash.Proof.left0 ℝ _ qq217 qq146 qq251 Cash.Proof.z qq146 qq274 (@Cash.Proof.azl ℝ qq9 qq146)
     have qq276 := @Cash.Proof.cLeaf ℝ qq9 qq183 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
     have qq277 := @Cash.Proof.right0 ℝ _ qq269 qq270 qq221 Cash.Proof.z qq270 qq276 (@Cash.Proof.azl ℝ qq9 qq270)
     let qq278 := Cash.Proof.node qq252 qq270
     have qq279 := @Cash.Proof.right1 ℝ _ qq252 (Cash.Proof.node qq269 qq270) qq221 qq270 qq278 qq277 (@Cash.Proof.aj ℝ qq9 qq252 qq270)
     have qq280 := Cash.Proof.both _ _ _ _ _ _ _ qq275 qq279 (@Cash.Proof.aj ℝ qq9 qq146 qq278)
     let qq281 := Cash.Proof.node qq207 qq254
     have qq282 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq9 qq207 qq254) (@Cash.Proof.aj ℝ qq9 qq206 qq281)
     let qq283 := Cash.Proof.node qq206 qq281
     let qq284 := Cash.Proof.node qq146 qq278
     have qq285 := Cash.Proof.both _ _ _ _ _ _ _ qq282 qq280 (@Cash.Proof.aj ℝ qq9 qq283 qq284)
     have qq287 := @Cash.Proof.cLeaf ℝ qq9 qq66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq288 := @Cash.Proof.cLeaf ℝ qq9 qq68 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
     have qq289 := @Cash.Proof.cLeaf ℝ qq9 qq78 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
     have qq290 := @Cash.Proof.both ℝ _ qq69 qq79 qq203 qq204 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq288 qq289 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq291 := @Cash.Proof.cLeaf ℝ qq9 qq59 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
     have qq292 := @Cash.Proof.both ℝ _ qq92 qq76 qq207 qq254 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq290 qq291 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq293 := @Cash.Proof.both ℝ _ qq67 qq94 qq206 qq281 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq287 qq292 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq294 := @Cash.Proof.cLeaf ℝ qq9 qq87 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
     have qq295 := @Cash.Proof.cLeaf ℝ qq9 qq85 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
     have qq296 := @Cash.Proof.both ℝ _ qq88 qq86 qq142 qq143 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq294 qq295 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq297 := @Cash.Proof.cLeaf ℝ qq9 qq60 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
     have qq298 := @Cash.Proof.cLeaf ℝ qq9 qq57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq299 := @Cash.Proof.both ℝ _ qq61 qq58 qq252 qq270 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq297 qq298 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq300 := @Cash.Proof.both ℝ _ qq90 qq71 qq146 qq278 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq296 qq299 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq301 := @Cash.Proof.both ℝ _ qq96 qq97 qq283 qq284 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq293 qq300 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
     have qq303 := fun (qq1 : ¬qq4 ≤ q + qq5 * (H + Market.tax P * fmt X + 3 * log 2) + qq5 * β + qq8 * Nat.cast τ * log 2) => have qq199 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq198 (@Cash.Proof.negLE ℝ _ qq4 _ qq1) :);
       have qq224 := (Cash.Proof.hmul _ _ _ _ _ qq199 (@Cash.Proof.hpos ℝ qq9 (⟨1, 0, 2⟩) rfl) qq223 :); have qq233 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq150 qq224
       (Cash.Proof.both _ _ _ _ _ _ _ qq226 qq231 qq232) :); have qq286 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq233 qq273 qq285 :);
       have qq302 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq100 qq286 qq301 :); (Cash.Proof.hfalse qq302 :)
     exact Classical.byContradiction qq303)


lemma Q_upper {x : Stock (Domestic S K)} (hx : 0 ≤ x) :
    a.Q k x ≤ (cold K).Q P.frozen x + k.val * (a.height k x + P.tax * bulk x) := by
  obtain ⟨g,hg⟩ := P.realize hx
  have hfmt := ((hg.map a.embed).cost _ size_mul).const_mul P.tax
  rw [a.bulk_eq] at hfmt
  have h := (((hg.map a.embed).cost _ (a.session k).high_mul).add hfmt).add
    (P.ρsmall.mul_const (3*log 2))
  rw [zero_mul, add_zero] at h
  apply le_of_tendsto_of_tendsto' (a.limit k hg)
    (((cold K).limit _ hg).add (h.const_mul k.val))
  intro n
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := P.ρ n
   let q3 := raw (cold K) (Market.frozen P) (g n)
   let q4 := k.val
   let q5 := Session.high (session a k) (DFunLike.coe (embed a) (g n))
   let q6 := size (DFunLike.coe (embed a) (g n))
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q9 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q11 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q10 q11
   have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (@Market.ρpos V S P n)
   have q14 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre q6 1 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Market.tax P) _ _ _ 1 q14) (@Eq.refl Bool true)
   have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Market.tax P)) (@Cash.Proof.normAtom ℝ q9 q6) q15
   let q17 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   let q19 := Cash.Proof.pre (Market.tax P) 1 (Cash.Proof.pre q6 1 Cash.Proof.eps)
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   have q21 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q16 (@Cash.Proof.ajs ℝ q9 q18 q20)
   have q22 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q22 rfl
   have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 3) (@Cash.Proof.normAtom ℝ q9 (log 2)) q23
   have q25 := @Cash.Proof.ajs ℝ q9 q18 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
   have q26 := @Cash.Proof.aj ℝ q9 q20 (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) q18)
   have q27 := Cash.Proof.normAdd _ _ _ _ _ q21 q24 (Cash.Proof.left1 _ _ _ _ _ q25 q26)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q22) rfl
   have q29 := @Cash.Proof.preL ℝ _ q4 Cash.Proof.eps q17 q17 1 (@Cash.Proof.epsL ℝ q9 q17)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
   let q31 := Cash.Proof.pre q4 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   let q32 := Cash.Proof.leaf ⟨3, 0, 0⟩ q31
   let q33 := Cash.Proof.pre q4 1 q17
   let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
   have q35 := Cash.Proof.mulR _ _ _ _ _ _ q28 q30 (@Cash.Proof.ajs ℝ q9 q32 q34)
   have q36 := @Cash.Proof.preL ℝ _ q4 Cash.Proof.eps q19 q19 1 (@Cash.Proof.epsL ℝ q9 q19)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
   let q38 := Cash.Proof.pre q4 1 q19
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q40 := Cash.Proof.node q34 q32
   have q41 := Cash.Proof.mulR _ _ _ _ _ _ q37 q35 (@Cash.Proof.aj ℝ q9 q39 q40)
   have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) q27 q41
   have q43 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q42 (@Cash.Proof.aj ℝ _ _ _)
   let q44 := Cash.Proof.pre (raw a k (g n)) 1 Cash.Proof.eps
   have q45 := @Cash.Proof.cLeaf ℝ q9 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (raw a k (g n))) q45
   let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
   let q48 := Cash.Proof.node q47 q39
   have q49 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q39 q47) (@Cash.Proof.aj ℝ q9 q48 q40)
   let q50 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q51 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (Cash.Proof.node q48 q40)
   have q52 := Cash.Proof.normSub _ _ _ _ _ q43 q46 (Cash.Proof.left1 _ _ _ _ _ q49 q51)
   have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (@raw_upper _ S _ _ P a k _ qi3 qi4 (g n))
   have q54 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q44)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q54 rfl
   have q56 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q38 q38 1 (@Cash.Proof.epsL ℝ q9 q38)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 (@Eq.refl Bool true)
   let q58 := Cash.Proof.pre q2 1 q44
   let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   let q60 := Cash.Proof.pre q2 1 q38
   let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
   have q62 := Cash.Proof.mulR _ _ _ _ _ _ q55 q57 (@Cash.Proof.aj ℝ q9 q59 q61)
   have q63 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q33 q33 1 (@Cash.Proof.epsL ℝ q9 q33)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
   have q65 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q31 q31 1 (@Cash.Proof.epsL ℝ q9 q31)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q65 (@Eq.refl Bool true)
   let q67 := Cash.Proof.pre q2 1 q33
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   let q69 := Cash.Proof.pre q2 1 q31
   let q70 := Cash.Proof.leaf ⟨3, 0, 0⟩ q69
   have q71 := Cash.Proof.mulR _ _ _ _ _ _ q64 q66 (@Cash.Proof.aj ℝ q9 q68 q70)
   have q72 := Cash.Proof.mulR _ _ _ _ _ _ q62 q71 (@Cash.Proof.aj ℝ _ _ _)
   have q73 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q50 q50 1 (@Cash.Proof.epsL ℝ q9 q50)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 (@Eq.refl Bool true)
   let q75 := Cash.Proof.pre q2 1 q50
   let q76 := Cash.Proof.node q68 q70
   have q77 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.node (Cash.Proof.node q59 q61) q76)
   have q78 := Cash.Proof.hmul _ _ _ _ _ q13 q53 (Cash.Proof.mulR _ _ _ _ _ _ q74 q72 q77)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ _ _ 1 q14) rfl
   have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.normAtom ℝ q9 q6) q79
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ q2 _ _ q19 1 (Cash.Proof.preL (Market.tax P) _ _ _ 1 q14)) rfl
   have q82 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Market.tax P)) q80 q81
   have q83 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q17)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
   have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.normAtom ℝ q9 q5) q84
   let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q17)
   let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q19)
   have q88 := Cash.Proof.normAdd _ _ _ _ _ q85 q82 (@Cash.Proof.ajs ℝ q9 q86 q87)
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q22) rfl
   have q90 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q24 q89
   let q91 := Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
   have q92 := @Cash.Proof.aj ℝ q9 q87 (Cash.Proof.node q91 q86)
   have q93 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q86 q91) q92
   have q94 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preL q4 _ _ _ 1 q22)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q94 rfl
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q29) rfl
   have q97 := Cash.Proof.mulR _ _ _ _ _ _ q95 q96 (@Cash.Proof.ajs ℝ q9 q70 q68)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q36) rfl
   have q99 := Cash.Proof.mulR _ _ _ _ _ _ q98 q97 (@Cash.Proof.aj ℝ q9 q61 q76)
   have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) (Cash.Proof.normAdd _ _ _ _ _ q88 q90 q93) q99
   have q101 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ q2 q3 _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.normAtom ℝ q9 q3) q74) q100 (@Cash.Proof.ajs ℝ _ _ _)
   have q102 := @Cash.Proof.cLeaf ℝ q9 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q103 := @Cash.Proof.cLeaf ℝ q9 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q104 := @Cash.Proof.cLeaf ℝ q9 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q105 := @Cash.Proof.cLeaf ℝ q9 q69 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q106 := @Cash.Proof.both ℝ _ q68 q70 (Cash.Proof.leaf ⟨0, 1, 0⟩ q67) (Cash.Proof.leaf ⟨0, 3, 0⟩ q69) Cash.Proof.z Cash.Proof.z Cash.Proof.z q104 q105 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q107 := Cash.Proof.both _ _ _ _ _ _ _ q103 q106 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q108 := Cash.Proof.both _ _ _ _ _ _ _ q107 q102 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   have q111 := @Cash.Proof.normMul ℝ _ q2 (raw a k (g n)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) q110 (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.normAtom ℝ q9 (raw a k (g n))) q109
   let q112 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
   let q113 := Cash.Proof.node q110 q112
   let q114 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q67) (Cash.Proof.leaf ⟨0, 3, 0⟩ q69)
   have q115 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q110 q112) (@Cash.Proof.aj ℝ q9 q113 q114)
   have q116 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q113 q114) (Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
   have q117 := Cash.Proof.normSub _ _ _ _ _ q111 (Cash.Proof.normNeg _ _ _ q101 q108) (Cash.Proof.right0 _ _ _ _ _ q115 q116)
   have q119 := @Cash.Proof.cLeaf ℝ q9 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q120 := @Cash.Proof.both ℝ _ q59 q61 q110 q112 Cash.Proof.z Cash.Proof.z Cash.Proof.z q119 q103 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q121 := @Cash.Proof.both ℝ _ (Cash.Proof.node q59 q61) q76 q113 q114 Cash.Proof.z Cash.Proof.z Cash.Proof.z q120 q106 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q122 := Cash.Proof.both _ _ _ _ _ _ _ q121 q102 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q124 := fun (q1 : ¬q2 * raw a k (g n) ≤ q2 * q3 + q4 * (q2 * q5 + Market.tax P * (q2 * q6) + q2 * (3 * log 2))) => have q118 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q117 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q123 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q78 q118 q122 :); (Cash.Proof.hfalse q123 :)
   exact Classical.byContradiction q124)


/-- Raw product inequality. Decompose cold characters with place budgets
chosen to level all the answer costs just below the cold one. -/
lemma raw_product (hk : 0 < k.val) (s : Finset (FinPlace K)) (g : Domestic S K) :
    ∑ _ ∈ spots s, (cold K).raw P.frozen g ≤
      ∑ w ∈ spots s, ((warm w).raw k g +
        (P.fee * bits (spots s) + 1 + k.val * log (gap K))) := by
  let a₀ := cold K
  obtain ⟨X,_,L,T,h,ht,rfl⟩ := domestic_presentation g
  let q (w : Place K) := (warm w).raw k (dpack L h ht)
  let q₀ := (a₀.session P.frozen).q L (a₀.σ ∘ T)
  let d := P.fee * bits (spots s)
  rw [raw_pack]
  change ∑ _ ∈ _, q₀ ≤ ∑ w ∈ _, (q w + (d + 1 + _))
  let β w := (q₀ - d - 1 - q w) / k.val
  have eq w : q w + k.val * β w = q₀ - d - 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qqi1 _ _ qqi2 qqi3
                                                    let qq2 := k.val
                                                    let qq3 := q w + qq2 * β w
                                                    let qq4 := q₀ - d - 1
                                                    let qq6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    let qq7 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                                    have qq8 := @Cash.Proof.cLeaf ℝ qq6 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq2) qq8
                                                    have qq10 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
                                                    have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) qq9 qq10
                                                    have qq13 := fun (qq5 : qq2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq11 qq5
                                                    let qq15 := Cash.Proof.pre qq2⁻¹ 1 Cash.Proof.eps
                                                    have qq16 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq15)
                                                    have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
                                                    have qq18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq2) (@Cash.Proof.normAtom ℝ qq6 (qq2⁻¹)) qq17
                                                    let qq19 := Cash.Proof.pre qq2 1 qq15
                                                    have qq20 := @Cash.Proof.cLeaf ℝ qq6 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq6) (Cash.Proof.normNeg _ _ _ qq18 qq20) (@Cash.Proof.aj ℝ _ _ _)
                                                    have qq23 := fun (qq14 : qq2 * qq2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq21 qq14
                                                    have qq24 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq6 qq2))
                                                    have qq26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq27 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
                                                    have qq28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq2) qq26 qq27
                                                    have qq29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq28 hk
                                                    have qq30 := @Cash.Proof.cLeaf ℝ qq6 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have qq32 := fun (qq25 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq25 qq29 qq30)
                                                    have qq33 := Or.resolve_left (Or.imp qq13 qq23 (And.right (And.right qq24))) qq32
                                                    let qq34 := Session.q (session a₀ (Market.frozen P)) L (DFunLike.coe a₀.σ ∘ T)
                                                    have qq35 := Cash.Proof.preR qq34 _ _ _ 1 (@Cash.Proof.epsR ℝ qq6 qq15)
                                                    have qq36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq35) (@Eq.refl Bool true)
                                                    let qq37 := Cash.Proof.pre qq34 1 Cash.Proof.eps
                                                    have qq38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq37) (@Eq.refl Bool true)
                                                    let qq39 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq37
                                                    let qq40 := Cash.Proof.pre qq34 1 qq15
                                                    let qq41 := Cash.Proof.pre qq2 1 qq40
                                                    let qq42 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq41
                                                    have qq43 := Cash.Proof.mulL _ _ _ _ _ _ qq38 qq36 (@Cash.Proof.ajs ℝ qq6 qq39 qq42)
                                                    have qq44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                    have qq45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq19) rfl
                                                    have qq46 := Cash.Proof.mulL _ _ _ _ _ _ qq44 qq45 (@Cash.Proof.aj ℝ _ _ _)
                                                    let qq47 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq19
                                                    let qq48 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq47
                                                    let qq49 := Cash.Proof.node qq42 qq39
                                                    have qq50 := Cash.Proof.mulR _ _ _ _ _ _ qq46 qq43 (@Cash.Proof.aj ℝ qq6 qq48 qq49)
                                                    let qq51 : ℝ := Nat.cast (bits ↥(spots s))
                                                    have qq52 := Cash.Proof.preR qq51 _ _ _ 1 (@Cash.Proof.epsR ℝ qq6 qq15)
                                                    have qq53 := Cash.Proof.preL qq2 _ _ _ 1 (Cash.Proof.preR (Market.fee P) _ _ _ 1 qq52)
                                                    have qq54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq53 (@Eq.refl Bool true)
                                                    let qq55 := Cash.Proof.pre qq51 1 Cash.Proof.eps
                                                    let qq56 := Cash.Proof.pre (Market.fee P) 1 qq55
                                                    have qq57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq56) (@Eq.refl Bool true)
                                                    let qq58 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq56
                                                    let qq59 := Cash.Proof.pre (Market.fee P) 1 (Cash.Proof.pre qq51 1 qq15)
                                                    let qq60 := Cash.Proof.pre qq2 1 qq59
                                                    let qq61 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq60
                                                    have qq62 := Cash.Proof.mulL _ _ _ _ _ _ qq57 qq54 (@Cash.Proof.ajs ℝ qq6 qq58 qq61)
                                                    have qq63 := Cash.Proof.mulR _ _ _ _ _ _ qq50 qq62 (@Cash.Proof.aj ℝ _ _ _)
                                                    have qq64 := @Finite.of_fintype X qqi3
                                                    let qq65 := raw (warm w) k (dpack L h ht)
                                                    let qq66 := Cash.Proof.pre qq65 1 Cash.Proof.eps
                                                    have qq67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq66) (@Eq.refl Bool true)
                                                    have qq68 := Cash.Proof.preR qq65 _ _ _ 1 (@Cash.Proof.epsR ℝ qq6 qq19)
                                                    have qq69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq68 rfl
                                                    let qq70 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq66
                                                    let qq71 := Cash.Proof.pre qq65 1 qq19
                                                    let qq72 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq71
                                                    have qq73 := Cash.Proof.mulL _ _ _ _ _ _ qq67 qq69 (@Cash.Proof.aj ℝ qq6 qq70 qq72)
                                                    let qq74 := Cash.Proof.node qq48 qq49
                                                    let qq75 := Cash.Proof.node qq61 qq58
                                                    have qq76 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq74 qq75) (Cash.Proof.node qq70 qq72)
                                                    have qq77 := Cash.Proof.heqMul _ _ _ qq33 (Cash.Proof.mulR _ _ _ _ _ _ qq63 qq73 qq76)
                                                    have qq78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                    have qq79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq19) rfl
                                                    have qq80 := Cash.Proof.mulL _ _ _ _ _ _ qq78 qq79 (@Cash.Proof.aj ℝ _ _ _)
                                                    have qq81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq41) (@Eq.refl Bool true)
                                                    have qq82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq37) (@Eq.refl Bool true)
                                                    let qq83 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq41
                                                    let qq84 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq37
                                                    have qq85 := Cash.Proof.mulL _ _ _ _ _ _ qq81 qq82 (@Cash.Proof.aj ℝ qq6 qq83 qq84)
                                                    let qq86 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq19)
                                                    let qq87 := Cash.Proof.node qq83 qq84
                                                    have qq88 := Cash.Proof.mulL _ _ _ _ _ _ qq80 qq85 (@Cash.Proof.aj ℝ qq6 qq86 qq87)
                                                    have qq89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq60) (@Eq.refl Bool true)
                                                    have qq90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq56) (@Eq.refl Bool true)
                                                    let qq91 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq60
                                                    let qq92 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq56
                                                    have qq93 := Cash.Proof.mulL _ _ _ _ _ _ qq89 qq90 (@Cash.Proof.aj ℝ qq6 qq91 qq92)
                                                    let qq94 := Cash.Proof.node qq86 qq87
                                                    let qq95 := Cash.Proof.node qq91 qq92
                                                    have qq96 := Cash.Proof.mulL _ _ _ _ _ _ qq88 qq93 (@Cash.Proof.aj ℝ qq6 qq94 qq95)
                                                    have qq97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq66) (@Eq.refl Bool true)
                                                    have qq98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq71) (@Eq.refl Bool true)
                                                    let qq99 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq66
                                                    let qq100 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq71
                                                    have qq101 := Cash.Proof.mulL _ _ _ _ _ _ qq97 qq98 (@Cash.Proof.aj ℝ qq6 qq99 qq100)
                                                    let qq102 := Cash.Proof.node qq94 qq95
                                                    let qq103 := Cash.Proof.node qq99 qq100
                                                    have qq104 := Cash.Proof.mulL _ _ _ _ _ _ qq96 qq101 (@Cash.Proof.aj ℝ qq6 qq102 qq103)
                                                    have qq106 := @Cash.Proof.preL ℝ _ (Market.fee P) Cash.Proof.eps qq55 qq55 1 (@Cash.Proof.epsL ℝ qq6 qq55)
                                                    have qq107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq106 (@Eq.refl Bool true)
                                                    have qq108 := @Cash.Proof.normMul ℝ _ (Market.fee P) qq51 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Market.fee P) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq55) qq58
                                                      (@Cash.Proof.normAtom ℝ qq6 (Market.fee P)) (@Cash.Proof.normAtom ℝ qq6 qq51) qq107
                                                    have qq109 := @Cash.Proof.cLeaf ℝ qq6 qq56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq110 := @Cash.Proof.normNeg ℝ _ (Market.fee P * qq51) qq58 qq92 qq108 qq109
                                                    have qq111 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq34) qq110 (@Cash.Proof.aj ℝ qq6 qq84 qq92)
                                                    have qq112 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq113 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq6) qq112
                                                    have qq114 := Cash.Proof.normSub _ _ _ _ _ qq111 qq113 (@Cash.Proof.left0 ℝ _ qq84 qq92 _ _ _ (@Cash.Proof.ajs ℝ _ qq84 _) (@Cash.Proof.aj ℝ _ _ qq92))
                                                    have qq115 := Cash.Proof.preL qq51 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq15)
                                                    have qq116 := @Cash.Proof.preL ℝ _ (Market.fee P) qq55 qq15 (Cash.Proof.pre qq51 1 qq15) 1 qq115
                                                    have qq117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq116 (@Eq.refl Bool true)
                                                    have qq118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq15) rfl
                                                    have qq119 := Cash.Proof.preL qq34 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq15)
                                                    have qq120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq119 rfl
                                                    let qq121 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
                                                    have qq122 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq15) qq121
                                                    let qq123 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq15) qq121
                                                    let qq124 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq59
                                                    have qq125 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq118 qq120 qq122) qq117 (@Cash.Proof.ajs ℝ qq6 qq123 qq124)
                                                    have qq126 := Cash.Proof.preL qq65 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq15)
                                                    have qq127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq126 rfl
                                                    have qq128 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq124 qq123) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq65 1 qq15))
                                                    have qq129 := @Cash.Proof.cLeaf ℝ qq6 qq66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq130 := @Cash.Proof.normNeg ℝ _ qq65 qq70 qq99 (@Cash.Proof.normAtom ℝ qq6 qq65) qq129
                                                    have qq131 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq84) qq92) qq99
                                                    have qq132 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq114 qq130 qq131) (@Cash.Proof.normAtom ℝ qq6 (qq2⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ qq125 qq127 qq128)
                                                    have qq133 := Eq.trans (@Cash.Rules.div_rule ℝ qq6 (qq4 - q w) qq2) qq132
                                                    have qq134 := @Cash.Proof.preL ℝ _ qq2 Cash.Proof.eps qq59 qq59 1 (@Cash.Proof.epsL ℝ qq6 qq59)
                                                    have qq135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq134 (@Eq.refl Bool true)
                                                    have qq136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq16 rfl
                                                    have qq137 := @Cash.Proof.preL ℝ _ qq2 Cash.Proof.eps qq40 qq40 1 (@Cash.Proof.epsL ℝ qq6 qq40)
                                                    have qq138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq137 (@Eq.refl Bool true)
                                                    let qq139 := Cash.Proof.node qq47 qq42
                                                    have qq140 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq15) qq121 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7) qq47 qq42 qq139 qq136 qq138 (@Cash.Proof.aj ℝ qq6 qq47 qq42)
                                                    have qq141 := @Cash.Proof.mulR ℝ _ qq124 qq123 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7) qq61 qq139 (Cash.Proof.node qq139 qq61) qq135 qq140 (@Cash.Proof.ajs ℝ qq6 qq61 qq139)
                                                    have qq142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qq65 _ _ _ 1 qq16) rfl
                                                    have qq143 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq139 qq61) qq72
                                                    have qq144 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq2) qq133 (Cash.Proof.mulR _ _ _ _ _ _ qq141 qq142 qq143)
                                                    have qq145 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq65) qq144 (@Cash.Proof.right1 ℝ _ _ qq72 qq70 _ _ (@Cash.Proof.aj ℝ qq6 qq70 qq72) (@Cash.Proof.aj ℝ _ _ _))
                                                    have qq146 := @Cash.Proof.cLeaf ℝ qq6 qq71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have qq147 := @Cash.Proof.both ℝ _ qq70 qq72 qq99 qq100 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq129 qq146 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq148 := @Cash.Proof.cLeaf ℝ qq6 qq60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have qq149 := @Cash.Proof.cLeaf ℝ qq6 qq19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have qq150 := @Cash.Proof.cLeaf ℝ qq6 qq41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq151 := @Cash.Proof.both ℝ _ qq47 qq42 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq19) qq83 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq149 qq150 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq152 := Cash.Proof.both _ _ _ _ _ _ _ qq151 qq148 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq153 := Cash.Proof.both _ _ _ _ _ _ _ qq152 qq147 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq154 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.both ℝ _ _ qq92 _ qq91 qq94 qq95 qq102 (@Cash.Proof.both ℝ _ _ qq84 _ qq83 qq86 qq87 qq94 (@Cash.Proof.aj ℝ _ _ _)
                                                      (@Cash.Proof.ajs ℝ _ qq84 qq83) (@Cash.Proof.aj ℝ qq6 qq86 qq87)) (@Cash.Proof.ajs ℝ _ qq92 qq91) (@Cash.Proof.aj ℝ qq6 qq94 qq95)) (@Cash.Proof.aj ℝ qq6 qq102 qq103)
                                                    have qq155 := Cash.Proof.normSub _ _ _ _ _ qq114 (Cash.Proof.normNeg _ _ _ qq145 qq153) qq154
                                                    have qq156 := fun (qq105 : Cash.Proof.cmp Cash.Proof.Kind.gt qq3 qq4) => Cash.Proof.certify _ _ _ _ qq155 qq105
                                                    have qq158 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have qq159 := @Cash.Proof.cLeaf ℝ qq6 qq37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq160 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq84 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq39 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq158 qq159
                                                      (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq161 := @Cash.Proof.cLeaf ℝ qq6 qq56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have qq162 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq84) qq92 (Cash.Proof.node (Cash.Proof.leaf
                                                      ⟨1, 0, 0⟩ Cash.Proof.eps) qq39) qq58 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq160 qq161 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq163 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.both ℝ _ qq139 qq61 _ qq58 qq74 qq75 _ (@Cash.Proof.both ℝ _ qq47 qq42 _ qq39 qq48 qq49 qq74 (@Cash.Proof.ajs ℝ _ qq47 _)
                                                      (@Cash.Proof.aj ℝ _ qq42 qq39) (@Cash.Proof.aj ℝ qq6 qq48 qq49)) (@Cash.Proof.aj ℝ _ qq61 qq58) (@Cash.Proof.aj ℝ _ qq74 qq75)) qq76
                                                    have qq164 := Cash.Proof.normSub _ _ _ _ _ qq145 (Cash.Proof.normNeg _ _ _ qq114 qq162) qq163
                                                    have qq165 := fun (qq157 : Cash.Proof.cmp Cash.Proof.Kind.gt qq4 qq3) => Cash.Proof.certify _ _ _ _ qq164 qq157
                                                    have qq168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq41) rfl
                                                    have qq169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq37) rfl
                                                    have qq170 := @Cash.Proof.mulL ℝ _ qq83 qq84 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq42 qq39 qq49 qq168 qq169 (@Cash.Proof.aj ℝ qq6 qq42 qq39)
                                                    have qq171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                    have qq172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq19) rfl
                                                    have qq173 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq47
                                                    have qq174 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq171 qq172 qq173) qq170 (@Cash.Proof.aj ℝ qq6 qq48 qq49)
                                                    have qq175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq60) rfl
                                                    have qq176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq56) rfl
                                                    have qq177 := @Cash.Proof.mulL ℝ _ qq91 qq92 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq61 qq58 qq75 qq175 qq176 (@Cash.Proof.aj ℝ qq6 qq61 qq58)
                                                    have qq178 := @Cash.Proof.mulL ℝ _ qq94 qq95 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq74 qq75 (Cash.Proof.node qq74 qq75) qq174 qq177 (@Cash.Proof.aj ℝ qq6 qq74 qq75)
                                                    have qq179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq66) rfl
                                                    have qq180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq71) rfl
                                                    have qq181 := @Cash.Proof.mulL ℝ _ qq99 qq100 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq70 qq72 (Cash.Proof.node qq70 qq72) qq179 qq180 (@Cash.Proof.aj ℝ qq6 qq70 qq72)
                                                    have qq182 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq77 qq104) (Cash.Proof.mulL _ _ _ _ _ _ qq178 qq181 qq76)
                                                    have qq183 := @Cash.Proof.cLeaf ℝ qq6 qq41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have qq184 := @Cash.Proof.both ℝ _ qq83 qq84 qq42 qq39 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq183 qq159 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq185 := Cash.Proof.both _ _ _ _ _ _ _ qq158 qq20 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq186 := Cash.Proof.both _ _ _ _ _ _ _ qq185 qq184 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq187 := @Cash.Proof.cLeaf ℝ qq6 qq60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq188 := @Cash.Proof.both ℝ _ qq91 qq92 qq61 qq58 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq187 qq161 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq189 := @Cash.Proof.both ℝ _ qq94 qq95 qq74 qq75 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq186 qq188 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq190 := @Cash.Proof.cLeaf ℝ qq6 qq66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have qq191 := @Cash.Proof.cLeaf ℝ qq6 qq71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq192 := @Cash.Proof.both ℝ _ qq99 qq100 qq70 qq72 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq190 qq191 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq193 := @Cash.Proof.both ℝ _ qq102 qq103 (Cash.Proof.node qq74 qq75) (Cash.Proof.node qq70 qq72) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq189 qq192
                                                      (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                    have qq195 := fun (qq167 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node qq102 qq103)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq167 qq182 qq193)
                                                    have qq197 := fun (qq1 : ¬qq3 = qq4) => have qq166 := (Or.imp qq156 qq165 (Cash.Proof.neCases _ _ _ qq1) :); have qq196 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq77 qq104)
                                                      (Or.resolve_left qq166 qq195) qq193 :); (Cash.Proof.hfalse qq196 :)
                                                    exact Classical.byContradiction qq197)

  suffices lo : ∑ w ∈ spots s, β w < ∑ _ ∈ spots s, log (gap K) by
    have better : ∑ w ∈ spots s, k.val * β w ≤ ∑ _ ∈ spots s, k.val * log (gap K) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_le_mul_iff_right₀ hk]
      exact lo.le
    simp_rw [← add_assoc]
    rw [Finset.sum_add_distrib]
    apply (add_le_add (le_refl _) better).trans'
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ => by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qqi1 _ _ qqi2 qqi3 _
                                           let qq2 := k.val
                                           let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           let qq4 : ℝ := Nat.cast (bits ↥(spots s))
                                           let qq5 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                                           have qq6 := Cash.Proof.preL (Market.fee P) _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq5)
                                           have qq7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq6 (@Eq.refl Bool true)
                                           have qq8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Market.fee P)) (@Cash.Proof.normAtom ℝ qq3 qq4) qq7
                                           let qq9 := Cash.Proof.pre (Market.fee P) 1 qq5
                                           have qq10 := @Cash.Proof.cLeaf ℝ qq3 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let qq11 := Session.q (session a₀ (Market.frozen P)) L (DFunLike.coe a₀.σ ∘ T)
                                           let qq12 := Cash.Proof.pre qq11 1 Cash.Proof.eps
                                           let qq13 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq12
                                           let qq14 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
                                           have qq15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq11) (Cash.Proof.normNeg _ _ _ qq8 qq10) (@Cash.Proof.ajs ℝ qq3 qq13 qq14)
                                           have qq16 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq16
                                           have qq18 := Cash.Proof.normSub _ _ _ _ _ qq15 qq17 (@Cash.Proof.left0 ℝ _ qq14 qq13 _ _ _ (@Cash.Proof.ajs ℝ _ qq14 _) (@Cash.Proof.aj ℝ _ _ qq13))
                                           have qq19 := @Finite.of_fintype X qqi3
                                           let qq20 := raw (warm w) k (dpack L h ht)
                                           have qq21 := @Cash.Rules.div_rule ℝ qq3 (q₀ - d - 1 - q w) qq2
                                           let qq22 := Cash.Proof.pre qq2⁻¹ 1 Cash.Proof.eps
                                           have qq23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq22) rfl
                                           have qq24 := Cash.Proof.preL qq4 _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq22)
                                           let qq25 := Cash.Proof.pre qq4 1 qq22
                                           have qq26 := @Cash.Proof.preL ℝ _ (Market.fee P) qq5 qq22 qq25 1 qq24
                                           have qq27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq26 (@Eq.refl Bool true)
                                           let qq28 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Market.fee P) 1 qq25)
                                           have qq29 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq22) qq28
                                           have qq30 := Cash.Proof.preL qq20 _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq22)
                                           have qq31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq30 rfl
                                           have qq32 := Cash.Proof.preL qq11 _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq22)
                                           have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq32 (@Eq.refl Bool true)
                                           let qq34 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq20 1 qq22)
                                           let qq35 := Cash.Proof.pre qq11 1 qq22
                                           let qq36 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq35
                                           have qq37 := Cash.Proof.mulL _ _ _ _ _ _ qq31 qq33 (@Cash.Proof.ajs ℝ qq3 qq34 qq36)
                                           have qq38 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq28 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq22)) (Cash.Proof.node qq36 qq34)
                                           have qq39 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq23 qq27 qq29) qq37 qq38
                                           let qq40 := Cash.Proof.pre qq20 1 Cash.Proof.eps
                                           have qq41 := @Cash.Proof.cLeaf ℝ qq3 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq20) qq41
                                           let qq43 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq40
                                           let qq44 := Cash.Proof.node qq43 qq13
                                           have qq45 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq14) qq44
                                           have qq46 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq3 qq13 qq43) qq45
                                           have qq47 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq18 qq42 qq46) (@Cash.Proof.normAtom ℝ qq3 (qq2⁻¹)) qq39
                                           have qq48 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq22)
                                           have qq49 := Cash.Proof.preR (Market.fee P) _ _ _ 1 (Cash.Proof.preR qq4 _ _ _ 1 qq48)
                                           have qq50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq49 (@Eq.refl Bool true)
                                           have qq51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq48 rfl
                                           let qq52 := Cash.Proof.pre qq2 1 qq22
                                           let qq53 := Cash.Proof.pre (Market.fee P) 1 (Cash.Proof.pre qq4 1 qq52)
                                           let qq54 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq53
                                           let qq55 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq52
                                           have qq56 := Cash.Proof.mulR _ _ _ _ _ _ qq50 qq51 (@Cash.Proof.ajs ℝ qq3 qq54 qq55)
                                           have qq57 := @Cash.Proof.preL ℝ _ qq2 Cash.Proof.eps qq35 qq35 1 (@Cash.Proof.epsL ℝ qq3 qq35)
                                           have qq58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq57 (@Eq.refl Bool true)
                                           have qq59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qq20 _ _ _ 1 qq48) (@Eq.refl Bool true)
                                           let qq60 := Cash.Proof.pre qq2 1 qq35
                                           let qq61 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq60
                                           let qq62 := Cash.Proof.pre qq20 1 qq52
                                           let qq63 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq62
                                           have qq64 := Cash.Proof.mulR _ _ _ _ _ _ qq58 qq59 (@Cash.Proof.aj ℝ qq3 qq61 qq63)
                                           have qq65 := Cash.Proof.mulR _ _ _ _ _ _ qq56 qq64 (@Cash.Proof.ajs ℝ _ _ _)
                                           have qq66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq2) (Eq.trans qq21 qq47) qq65
                                           have qq67 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq20) qq66 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq55 qq54 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq54)
                                             (@Cash.Proof.aj ℝ _ qq55 _)) (@Cash.Proof.aj ℝ _ _ _))
                                           have qq68 := @Cash.Proof.cLeaf ℝ qq3 qq60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq69 := @Cash.Proof.cLeaf ℝ qq3 qq62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let qq70 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq60
                                           let qq71 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq62
                                           have qq72 := @Cash.Proof.both ℝ _ qq61 qq63 qq70 qq71 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq68 qq69 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                           have qq73 := @Cash.Proof.cLeaf ℝ qq3 qq52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have qq74 := @Cash.Proof.cLeaf ℝ qq3 qq53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let qq75 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
                                           let qq76 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq53
                                           have qq77 := @Cash.Proof.both ℝ _ qq54 qq75 qq76 qq43 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq74 qq41 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                           have qq78 := Cash.Proof.both _ _ _ _ _ _ _ qq73 qq77 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                           have qq79 := Cash.Proof.both _ _ _ _ _ _ _ qq72 qq78 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                           have qq80 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq70
                                           let qq81 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq70
                                           have qq82 := Cash.Proof.right0 _ _ _ _ _ qq80 (@Cash.Proof.aj ℝ qq3 qq81 qq71)
                                           let qq83 := Cash.Proof.node qq81 qq71
                                           have qq84 := Cash.Proof.left0 _ _ _ _ _ qq82 (@Cash.Proof.aj ℝ qq3 qq83 qq14)
                                           let qq85 := Cash.Proof.node qq76 qq44
                                           have qq86 := @Cash.Proof.right1 ℝ _ qq76 qq43 qq13 qq44 qq85 (@Cash.Proof.ajs ℝ qq3 qq13 qq43) (@Cash.Proof.aj ℝ qq3 qq76 qq44)
                                           let qq87 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq52
                                           have qq88 := Cash.Proof.right1 _ _ _ _ _ qq86 (@Cash.Proof.aj ℝ qq3 qq87 qq85)
                                           have qq89 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq83 qq14) (Cash.Proof.node qq87 qq85)
                                           have qq90 := Cash.Proof.normSub _ _ _ _ _ qq18 (Cash.Proof.normNeg _ _ _ qq67 qq79) (Cash.Proof.both _ _ _ _ _ _ _ qq84 qq88 qq89)
                                           have qq91 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq90 (eq w)
                                           have qq92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq62) (@Eq.refl Bool true)
                                           have qq93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                           have qq94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq60) (@Eq.refl Bool true)
                                           have qq95 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq61
                                           let qq96 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq61
                                           have qq97 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq70 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq61 qq96 qq93 qq94 qq95
                                           have qq98 := Cash.Proof.mulL _ _ _ _ _ _ qq97 qq92 (@Cash.Proof.aj ℝ qq3 qq96 qq63)
                                           have qq99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq9) (@Eq.refl Bool true)
                                           have qq100 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq96 qq63) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9)
                                           have qq101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq52) (@Eq.refl Bool true)
                                           have qq102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq53) (@Eq.refl Bool true)
                                           have qq103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq40) (@Eq.refl Bool true)
                                           have qq104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq12) (@Eq.refl Bool true)
                                           let qq105 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq12
                                           have qq106 := Cash.Proof.mulL _ _ _ _ _ _ qq103 qq104 (@Cash.Proof.aj ℝ qq3 qq75 qq105)
                                           let qq107 := Cash.Proof.node qq75 qq105
                                           have qq108 := Cash.Proof.mulL _ _ _ _ _ _ qq102 qq106 (@Cash.Proof.aj ℝ qq3 qq54 qq107)
                                           let qq109 := Cash.Proof.node qq54 qq107
                                           have qq110 := Cash.Proof.mulL _ _ _ _ _ _ qq101 qq108 (@Cash.Proof.aj ℝ qq3 qq55 qq109)
                                           have qq111 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq98 qq99 qq100) qq110 (@Cash.Proof.aj ℝ _ _ _)
                                           have qq112 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ qq20 _ qq75 _ _ (@Cash.Proof.normAtom ℝ qq3 qq20) qq8 (@Cash.Proof.ajs ℝ _ qq75 _))
                                             (@Cash.Proof.normOne ℝ qq3) (@Cash.Proof.left0 ℝ _ _ qq75 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ qq75))) qq66 (@Cash.Proof.both ℝ _ _ qq75 _ _ _ _ _
                                             (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ qq61 qq63 _ qq96 _ qq95 (@Cash.Proof.aj ℝ qq3 qq96 qq63)) qq100) (@Cash.Proof.right1 ℝ _ qq55 qq54 qq75 _ _
                                             (@Cash.Proof.ajs ℝ _ qq75 qq54) (@Cash.Proof.aj ℝ _ qq55 _)) (@Cash.Proof.aj ℝ _ _ _))
                                           have qq113 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ qq83 qq14 _ _ _ (@Cash.Proof.both ℝ _ qq96 qq63 qq81 qq71 _ _ _ (@Cash.Proof.both ℝ _ _ qq61 _ qq70 _ _ _ qq16 qq68
                                             (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) qq69 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) qq10 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) qq78 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                           have qq114 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq11) (Cash.Proof.normNeg _ _ _ qq112 qq113) (@Cash.Proof.right1 ℝ _ _ _ qq13 _ _ qq88 qq89)
                                           have qq116 := @Cash.Proof.cLeaf ℝ qq3 qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have qq117 := @Cash.Proof.both ℝ _ qq75 qq105 qq43 qq13 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq41 qq116 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                           have qq118 := @Cash.Proof.both ℝ _ qq54 qq107 qq76 qq44 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq74 qq117 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                           have qq119 := @Cash.Proof.both ℝ _ qq55 qq109 qq87 qq85 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq73 qq118 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                           have qq120 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ qq83 qq14 _ _ _ (@Cash.Proof.both ℝ _ qq96 qq63 qq81 qq71 _ _ _ (@Cash.Proof.both ℝ _ _ qq61 _ qq70 _ _ _ qq16 qq68
                                             (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) qq69 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) qq10 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) qq119 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                           have qq122 := fun (qq1 : ¬q₀ ≤ q w + d + 1 + qq2 * β w) => have qq115 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq114 (@Cash.Proof.negLE ℝ _ q₀ _ qq1) :);
                                             have qq121 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq91 qq111) qq115 qq120 :); (Cash.Proof.hfalse qq121 :)
                                           exact Classical.byContradiction qq122)


  by_contra! hi
  suffices q₀ ≤ q₀ - 1 from by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qqi1 _ _ _ qqi2
                                let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have qq3 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq2) qq3
                                have qq5 := @Cash.Proof.normAtom ℝ qq2 (Session.q (session a₀ (Market.frozen P)) L (DFunLike.coe a₀.σ ∘ T))
                                have qq6 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Session.q (session a₀ (Market.frozen P)) L (DFunLike.coe a₀.σ ∘ T)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                have qq7 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Session.q (session a₀ (Market.frozen P)) L (DFunLike.coe a₀.σ ∘ T)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have qq8 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                have qq9 := @Cash.Proof.normSub _ qq2 _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq5 qq4 qq6) (Cash.Proof.normNeg _ _ _ qq5 qq7) (Cash.Proof.left1 _ _ _ _ _ qq7 qq8)
                                have qq10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq9 this
                                have qq11 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have qq12 := Cash.Proof.hadd _ _ _ _ _ qq10 (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) qq11
                                exact Classical.byContradiction (fun (qq1 : ¬False) => Cash.Proof.hfalse qq12))
  apply (a₀.session P.frozen).upper (a₀.nz h)
  intro A M f hf χ b _
  obtain ⟨ψ,hψ,sum⟩ := decompose s β hi
    ((χ.comp a₀.σ.toAddMonoidHom).comp (algebraMap (𝓞 K) K).toAddMonoidHom)
  have warm_q (w : spots s) : P.Quote M (reply f (ψ w) ((warm w.val).σ ∘ T)) (q₀ - d - 1) := by
    rw [← eq w.val]; dsimp only [q]; rw [raw_pack]
    exact ((warm w.val).session k).ask ((warm w.val).nz h) hf (hψ w w.property)
  apply (Market.quote_sum (card_le_bits _) warm_q).adjust
  · intro y
    simp only [reply,Function.comp_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.smul_sum]
    have hh := sum ⟨_,ht x⟩
    rw [← Finset.sum_attach] at hh
    exact congrArg _ hh.symm
  · rw [show (a₀.session P.frozen).k = 0 from rfl]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 _ _ qqi2 qqi3 _
     let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq3 := @Cash.Proof.normAtom ℝ qq2 (Nat.cast (bits ↥(spots s)))
     have qq4 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (Nat.cast (bits ↥(spots s))) 1 Cash.Proof.eps)
     have qq5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Market.fee P) _ _ _ 1 qq4) (@Eq.refl Bool true)
     have qq6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Market.fee P)) qq3 qq5
     have qq7 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Market.fee P) 1 (Cash.Proof.pre (Nat.cast (bits ↥(spots s))) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq8 := @Cash.Proof.normAtom ℝ qq2 (Session.q (session a₀ (Market.frozen P)) L (DFunLike.coe a₀.σ ∘ T))
     have qq9 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Session.q (session a₀ (Market.frozen P)) L (DFunLike.coe a₀.σ ∘ T)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Market.fee P) 1
       (Cash.Proof.pre (Nat.cast (bits ↥(spots s))) 1 Cash.Proof.eps)))
     have qq10 := Cash.Proof.normSub _ _ _ _ _ qq8 (Cash.Proof.normNeg _ _ _ qq6 qq7) qq9
     have qq11 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq2) qq11
     have qq13 := Cash.Proof.normSub _ _ _ _ _ qq10 qq12 (@Cash.Proof.ajs ℝ _ _ _)
     have qq14 := Cash.Proof.normAdd _ _ _ _ _ qq13 qq6 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have qq15 := @Cash.Proof.mzl ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
     have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.normAtom ℝ qq2 b) qq15
     have qq17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ qq8 qq12 (@Cash.Proof.ajs ℝ _ _ _)) qq16 (@Cash.Proof.azr ℝ _ _)
     have qq18 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq19 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Session.q (session a₀ (Market.frozen P)) L (DFunLike.coe a₀.σ ∘ T)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq20 := Cash.Proof.both _ _ _ _ _ _ _ qq18 qq19 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
     have qq21 := Cash.Proof.normSub _ _ _ _ _ qq14 (Cash.Proof.normNeg _ _ _ qq17 qq20) qq20
     have qq24 := fun (qq1 : ¬q₀ - d - 1 + Market.fee P * Nat.cast (bits ↥(spots s)) ≤ q₀ - 1 + 0 * b) => have qq22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq21 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
       have qq23 := (Cash.Proof.hadd _ _ _ _ _ qq22 (@Cash.Proof.hz ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z) :); (Cash.Proof.hfalse qq23 :)
     exact Classical.byContradiction qq24)


lemma Q_product (hk : 0 < k.val) (s : Finset (FinPlace K))
    {x : Stock (Domestic S K)} (hx : 0 ≤ x) :
    ∑ _ ∈ spots s, (cold K).Q P.frozen x ≤ ∑ w ∈ spots s, (warm w).Q k x := by
  obtain ⟨g,hg⟩ := P.realize hx
  let C := P.fee * bits (spots s) + 1 + k.val * log (gap K)
  have h (w : Place K) :
      Tendsto (fun n => P.ρ n * ((warm w).raw k (g n) + C))
        P.ultra (𝓝 ((warm w).Q k x)) := by
    simpa only [zero_mul, add_zero, mul_add] using
      ((warm w).limit k hg).add (P.ρsmall.mul_const C)
  apply le_of_tendsto_of_tendsto'
    (tendsto_finsetSum _ (fun _ _ => (cold K).limit _ hg))
    (tendsto_finsetSum _ (fun w _ => h w))
  intro n
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (raw_product k hk s _) (P.ρpos n).le

end Air
end OAI.NumberTheory.RankCircuits.PF
