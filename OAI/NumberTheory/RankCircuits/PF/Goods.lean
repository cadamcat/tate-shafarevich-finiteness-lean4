-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Rules
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor

/-!
# Nonzero tensors modulo local reindexing

Using supplied Bursa object monoid.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

def goods (S K : Type) [Field K] : Submonoid (Obj K S) where
  carrier := {o | o ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

abbrev Goods (S K : Type) [Field K] := (goods S K : Type _)

def pack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) : Goods S K :=
  ⟨(Raw.of L T).obj, Raw.obj_ne.mpr h⟩

lemma pack_mul [Finite X] [Finite Y] (L : Layout S X) (N : Layout S Y)
    {T : X → K} {U : Y → K} (h : T ≠ 0) (k : U ≠ 0) :
    pack L h * pack N k = pack (L.prod N) (tmul_ne_zero h k) := rfl

lemma pack_pow [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (n : ℕ) :
    pack L h ^ n = pack (L.pow n) (tpow_ne_zero h n) := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact (Raw.power_obj (Raw.of L T) n).symm


lemma presentation (g : Goods S K) :
    ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (T : X → K) (h : T ≠ 0),
      g = pack L h := by
  obtain ⟨r,hr⟩ := Obj.exists_rep g.val
  have : r.obj ≠ 0 := hr.symm ▸ (show g.val ≠ 0 from g.property)
  exact ⟨_, Fintype.ofFinite _, r.lay, r.val, Raw.obj_ne.mp this, Subtype.ext hr.symm⟩

section Descend
variable (f : {X : Type} → [Fintype X] → Layout S X → (X → K) → ℝ)

/-- Value on any presentation, if invariant. -/
def descend (g : Goods S K) : ℝ :=
  sInf {v | ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (T : X → K) (h : T ≠ 0),
    g = pack L h ∧ v = f L T}

lemma descend_pack
    (hf : ∀ {X Y} [Fintype X] [Fintype Y] {L : Layout S X} {N : Layout S Y}
      {T U}, T ≠ 0 → U ≠ 0 → ∀ e : X ≃ Y, L.Local N e →
      (∀ x, T x = U (e x)) → f N U ≤ f L T)
    [Fintype X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    descend f (pack L ht) = f L T := by
  apply IsLeast.csInf_eq
  refine ⟨⟨_,_,L,T,ht,rfl,rfl⟩, ?_⟩
  rintro _ ⟨Y,_,N,U,hu,eq,rfl⟩

  have hr : (Raw.of N U).obj = (Raw.of L T).obj := congrArg Subtype.val eq.symm
  obtain ⟨e,he,h⟩ := Raw.iso_of hr (Raw.obj_ne.mpr hu)
  exact hf hu ht e he h

end Descend

def size : Goods S K → ℝ := descend (fun {X} _ _ _ => fmt X)

lemma size_pack [Finite X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    size (pack L ht) = fmt X := by
  let := Fintype.ofFinite X
  unfold size
  refine descend_pack _ ?_ L ht
  intro X Y _ _ L N T U _ _ e _ _
  unfold fmt
  rw [Nat.card_congr e]

lemma size_nonneg (a : Goods S K) : 0 ≤ size a := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  rw [size_pack]
  exact fmt_nonneg X

lemma size_mul (a b : Goods S K) : size (a*b) = size a + size b := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  obtain ⟨Y,_,N,U,hu,rfl⟩ := presentation b
  have := nonempty_tensor ht
  have := nonempty_tensor hu
  rw [pack_mul,size_pack,size_pack,size_pack]
  simp only [fmt, Fintype.card_prod, Nat.card_eq_fintype_card, Nat.cast_mul]
  rw [Real.log_mul (by positivity) (by positivity)]


/-- Relabel sites. -/
def name {S'} (f : S → S') : Goods S K →* Goods S' K :=
  ((Obj.map f).toMonoidHom.comp (goods _ _).subtype).codRestrict (goods _ _)
    (fun g => mt (Obj.map_eq_zero f _).mp g.property)

lemma name_pack {S'} (f : S → S') [Finite X] (L : Layout S X)
    {T : X → K} (ht : T ≠ 0) : name f (pack L ht) = pack (L.map f) ht := rfl

namespace Session

variable (s : Session P K)

def high : Goods S K → ℝ := descend (fun _ T => s.ht T)

lemma ht_le [Finite X] {T : X → K} (ht : T ≠ 0)
    {b : ℝ} (h : ∀ x, s.v (T x) ≤ exp b) :
    s.ht T ≤ b := by
  obtain ⟨x,_,e⟩ := (s.ht_spec ht).2
  exact Real.exp_le_exp.mp (e ▸ h x)

lemma high_pack [Finite X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    s.high (pack L ht) = s.ht T := by
  let := Fintype.ofFinite X
  refine descend_pack _ ?_ L ht
  intro X Y _ _ L N T U ht hu e _ h
  refine s.ht_le hu ?_
  rintro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← h]
  exact (s.ht_spec ht).1 x


lemma high_mul (a b : Goods S K) : s.high (a*b) = s.high a + s.high b := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  obtain ⟨Y,_,N,U,hu,rfl⟩ := presentation b
  rw [pack_mul,high_pack,high_pack,high_pack]
  obtain ⟨h1,x,_,hx⟩ := s.ht_spec ht
  obtain ⟨h2,y,_,hy⟩ := s.ht_spec hu
  apply le_antisymm
  · refine s.ht_le (tmul_ne_zero ht hu) (fun a => ?_)
    rw [tmul_apply,map_mul,Real.exp_add]
    exact mul_le_mul (h1 _) (h2 _) (s.v.nonneg _) (Real.exp_pos _).le
  · have h := (s.ht_spec (tmul_ne_zero ht hu)).1 (x,y)
    rwa [tmul_apply,map_mul,hx,hy,← Real.exp_add,Real.exp_le_exp] at h

def raw : Goods S K → ℝ := descend (fun L T => s.q L T)

variable [Fintype V] [Nonempty V]

lemma raw_pack [Fintype X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    s.raw (pack L ht) = s.q L T := by
  refine descend_pack _ ?_ L ht
  intro X Y _ _ L N T U ht hu e he h
  exact s.q_iso_le hu ht e he (fun x => (h x).symm)


lemma raw_inc (a b : Goods S K) :
    s.k * s.high b ≤ s.raw (a*b) - s.raw a ∧
    s.raw (a*b) - s.raw a ≤ s.k * s.high b + P.spread * size b := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  obtain ⟨Y,_,N,U,hu,rfl⟩ := presentation b
  rw [pack_mul, raw_pack, raw_pack, high_pack, size_pack]
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5
     let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q3 := @Cash.Proof.normAtom ℝ q2 (q s (Layout.prod L N) (tmul T U))
     have q4 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Session.ht s U) 1 Cash.Proof.eps)
     have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 q4) rfl
     have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s.k) (@Cash.Proof.normAtom ℝ q2 (Session.ht s U)) q5
     have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (q s L T)) q6 (@Cash.Proof.aj ℝ _ _ _)
     have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (q s L T) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s.k 1 (Cash.Proof.pre (Session.ht s U) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q11 := Cash.Proof.normSub _ _ _ _ _ q3 (Cash.Proof.normNeg _ _ _ q7 q10) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q12 := @q_inc_lower _ S _ _ _ _ P _ _ _ qi3 s _ _ L N ht hu
     have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q12
     have q14 := Cash.Proof.normSub _ _ _ _ _ q3 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (q s L T)) q8) (@Cash.Proof.ajs ℝ _ _ _)
     have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (q s L T) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (q s (Layout.prod L N) (tmul T U)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q18 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.k 1 (Cash.Proof.pre (Session.ht s U) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (q s (Layout.prod L N) (tmul T U)) 1 Cash.Proof.eps))
     have q19 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (q s L T) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.k 1 (Cash.Proof.pre (Session.ht s U) 1 Cash.Proof.eps)))
       (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (q s (Layout.prod L N) (tmul T U)) 1 Cash.Proof.eps)))
     have q20 := Cash.Proof.normSub _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q14 q17) (Cash.Proof.right1 _ _ _ _ _ q18 q19)
     have q23 := fun (q1 : ¬s.k * Session.ht s U ≤ q s (Layout.prod L N) (tmul T U) - q s L T) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q22 := (Cash.Proof.hadd _ _ _ _ _ q13 q21
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q15 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q16 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q22 :)
     exact Classical.byContradiction q23)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5
     let q2 := q s (Layout.prod L N) (tmul T U)
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Session.ht s U) 1 Cash.Proof.eps)
     have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 q4) rfl
     have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s.k) (@Cash.Proof.normAtom ℝ q3 (Session.ht s U)) q5
     have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (q s L T)) q6 (@Cash.Proof.aj ℝ _ _ _)
     have q8 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (fmt Y) 1 Cash.Proof.eps)
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Market.spread P) _ _ _ 1 q8) rfl
     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Market.spread P)) (@Cash.Proof.normAtom ℝ q3 (fmt Y)) q9
     have q11 := Cash.Proof.normAdd _ _ _ _ _ q7 q10 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     let q12 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q13 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q13
     let q15 := Cash.Proof.pre (Market.spread P) 1 (Cash.Proof.pre (fmt Y) 1 Cash.Proof.eps)
     let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
     let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
     let q18 := Cash.Proof.pre s.k 1 (Cash.Proof.pre (Session.ht s U) 1 Cash.Proof.eps)
     let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
     let q20 := Cash.Proof.node q16 q17
     have q21 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q16 q17) (@Cash.Proof.aj ℝ q3 q19 q20)
     let q22 := Cash.Proof.pre (q s L T) 1 Cash.Proof.eps
     let q23 := Cash.Proof.node q19 q20
     have q24 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) q23
     have q25 := Cash.Proof.normSub _ _ _ _ _ q11 q14 (Cash.Proof.left1 _ _ _ _ _ q21 q24)
     have q26 := @q_inc_upper _ S _ _ _ _ P _ _ _ qi3 s _ _ L N ht hu
     have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 q26
     have q28 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (q s L T)) q28
     let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
     have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q29 (@Cash.Proof.ajs ℝ q3 q30 q31)
     have q33 := Cash.Proof.normAdd _ _ _ _ _ q6 q10 (@Cash.Proof.aj ℝ q3 q19 q16)
     have q34 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q35 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
     let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
     have q38 := @Cash.Proof.both ℝ _ q19 q16 q36 q37 Cash.Proof.z Cash.Proof.z Cash.Proof.z q34 q35 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     let q39 := Cash.Proof.node q37 q30
     have q40 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q30 q37) (@Cash.Proof.aj ℝ q3 q36 q39)
     let q41 := Cash.Proof.node q36 q39
     have q42 := Cash.Proof.left1 _ _ _ _ _ q40 (@Cash.Proof.aj ℝ q3 q31 q41)
     have q43 := Cash.Proof.normSub _ _ _ _ _ q32 (Cash.Proof.normNeg _ _ _ q33 q38) q42
     have q45 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q46 := @Cash.Proof.both ℝ _ q16 q17 q37 q30 Cash.Proof.z Cash.Proof.z Cash.Proof.z q35 q45 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q47 := @Cash.Proof.both ℝ _ q19 q20 q36 q39 Cash.Proof.z Cash.Proof.z Cash.Proof.z q34 q46 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q48 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) q23 q31 q41 Cash.Proof.z Cash.Proof.z Cash.Proof.z q28 q47 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q50 := fun (q1 : ¬q2 - q s L T ≤ s.k * Session.ht s U + Market.spread P * fmt Y) => have q44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q27 q44 q48) :)
     exact Classical.byContradiction q50)

end Session
end OAI.NumberTheory.RankCircuits.PF
