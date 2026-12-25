-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Virtual.Evaluation

/-!
# Fences and paths; steep support notation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

/-- One fence, guarding the halfspace ⟪u,k⟫ < b. -/
@[ext] structure Fence (F : Frame S) where
  u : F.M
  b : ℝ
  ne : u ≠ 0

variable {F : Frame S}

namespace Fence

def flip (f : Fence F) : Fence F := ⟨-f.u, -f.b, neg_ne_zero.mpr f.ne⟩

@[simp] lemma flip_flip (f : Fence F) : f.flip.flip = f := by simp [flip]

def side (f : Fence F) := half f.u f.b

lemma zero_mem (f : Fence F) : 0 ∈ f.side ↔ 0 < f.b := by simp [side]

end Fence

/-- Horizontal fences. -/
def east (F : Frame S) (r : ℝ) : Fence F := ⟨F.H, r, F.H_ne_zero⟩
abbrev west (F : Frame S) (r : ℝ) := (east F r).flip

lemma east_side (r) (k : F.M) : k ∈ (east F r).side ↔ k.fst < r := by
  simp only [east,Fence.side,mem_half, Frame.inner_H]
lemma west_side (r) (k : F.M) : k ∈ (west F r).side ↔ r < k.fst := by
  simp only [west,east,Fence.side,Fence.flip,mem_half,inner_neg_left, Frame.inner_H, neg_lt_neg_iff]

abbrev Gates (F : Frame S) := Finset (Fence F)

/-- Region allowed. -/
def region (s : Gates F) : Set F.M := {k | ∀ f ∈ s, k ∈ f.side}

@[simp] lemma region_empty : region (∅ : Gates F) = univ := by simp [region]

@[simp] lemma region_insert (s : Gates F) (f) :
    region (insert f s) = region s ∩ f.side := by ext; simp [region,and_comm]

@[simp] lemma region_singleton (f : Fence F) : region {f} = f.side := by simp [region]

def Away (s : Gates F) := ∃ f ∈ s, f.b < 0

lemma Away.insert {s : Gates F} (h : Away s) (f) : Away (insert f s) :=
  let ⟨g,hg,h⟩ := h
  ⟨g, Finset.mem_insert_of_mem hg,h⟩

/-- A regular cutting path for a cell. -/
inductive Path : Set F.M → Gates F → Prop
| start : Path univ ∅
| cut {U s} (h : Path U s) (f : Fence F) (ok : IsCut U f.u f.b) :
    Path (U ∩ f.side) (insert f s)

namespace Path

variable {U : Set F.M} {s : Gates F}

lemma cell (h : Path U s) : IsCell U := by
  cases h with
  | start => exact .univ
  | cut _ _ ok => exact ok.left

lemma eq (h : Path U s) : region s = U := by induction h <;> simp [*]

lemma dichotomy (h : Path U s) : 0 ∈ U ∨ Away s := by
  induction h with
  | start => exact .inl trivial
  | cut _ f ok ih =>
    rcases ih with h|h
    · rcases (ok.allowed h).lt_or_gt with hb|hb
      · exact .inr ⟨f,by simp,hb⟩
      · exact .inl ⟨h,f.zero_mem.mpr hb⟩
    · exact .inr (h.insert _)


lemma single (f : Fence F) (hb : f.b ≠ 0) : Path f.side {f} := by
  simpa using start.cut f ⟨.univ, f.ne, fun _ => hb⟩

lemma append (h : Path U s) (f : Fence F) (hf : U ⊆ f.side) :
    Path U (insert f s) := by
  simpa only [inter_eq_left.mpr hf] using h.cut f
    ⟨h.cell, f.ne, fun h0 => (f.zero_mem.mp (hf h0)).ne'⟩

end Path

lemma fence_disjoint (f : Fence F) : Disjoint f.side f.flip.side := by
  rw [disjoint_left]
  simp only [Fence.side,Fence.flip,mem_half,inner_neg_left,neg_lt_neg_iff]
  exact fun _ h g => h.not_gt g

lemma path {U : Set F.M} (h : IsCell U) : ∃ s, Path U s := by
  induction h with
  | univ => exact ⟨_,.start⟩
  | empty =>
    let f := east F 1
    have g := Path.single f one_ne_zero
    have p := g.cut f.flip ⟨g.cell, f.flip.ne, fun _ => neg_ne_zero.mpr one_ne_zero⟩
    rw [(fence_disjoint f).inter_eq] at p
    exact ⟨_,p⟩
  | cut h u b hu hb ih =>
    obtain ⟨s,p⟩ := ih
    exact ⟨_,p.cut ⟨u,b,hu⟩ ⟨h,hu,hb⟩⟩

lemma core_xy (F : Frame S) (x : ℝ) :
    x • F.H = Scene.xy x 0 := by simp [Frame.H, Scene.up, Scene.xy, ← WithLp.toLp_smul]

lemma site_core (F : Frame S) (x : ℝ) : F.site (x • F.H) = S.core x := by
  rw [core_xy]; exact F.apt.site_xy_zero _

def axis (F : Frame S) (x a : ℝ) : Line F.M := rod (x • F.H) a

lemma plot_rod (F : Frame S) (v a) : plot F (rod v a) = rod (F.site v) a := rfl
lemma plot_axis (F : Frame S) (x a) : plot F (axis F x a) = rod (S.core x) a := by
  rw [axis,plot_rod,site_core]

namespace Fence

def loc (f : Fence F) (x : ℝ) (n : ℕ) := (n:ℝ) • f.u + x • F.H

def line (f : Fence F) (x a : ℝ) : Line F.M :=
  fun n => ⟨f.loc x n, a-n*f.b⟩

lemma line_profile (f : Fence F) (x a n k) :
    (f.line x a n).profile k = a+x*k.fst+n*(⟪f.u,k⟫ - f.b) := by
  simp only [line,Pair.profile,loc,inner_add_left, real_inner_smul_left, Frame.inner_H]
  ring

lemma loc_site (f : Fence F) (x n) :
    F.site (f.loc x n) = Scene.shift x ((n:ℝ) • F.site f.u) :=
  (F.apt.site_shift ..).trans (by rw [F.apt.site_smul (Nat.cast_nonneg _)])

end Fence

lemma east_loc (F : Frame S) (r x n) :
    (east F r).loc x n = ((n:ℝ)+x) • F.H := (add_smul ..).symm
lemma west_loc (F : Frame S) (r x n) :
    (west F r).loc x n = (-(n:ℝ)+x) • F.H := by
  simp [Fence.loc,west,Fence.flip,east,add_smul]


namespace World

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
    {z w : Sig S L α} {x : ℝ} {s : Gates F} {f : Fence F}

def Steep (W : World S v α) (z : Sig S L α) (x : ℝ) (f : Fence F) :=
  ∃ a, W.Tap z (plot F (f.line x a))

def Keeps (W : World S v α) (z : Sig S L α) (x : ℝ) (s : Gates F) :=
  ∀ f ∈ s, W.Steep z x f

/-- Weaker: anchors can be arbitrary. -/
def Guard (W : World S v α) (z : Sig S L α) (s : Gates F) :=
  ∀ f ∈ s, ∃ x, W.Steep z x f

lemma Keeps.guard (h : W.Keeps z x s) : W.Guard z s :=
  fun _ hf => ⟨x,h _ hf⟩

lemma keeps_empty (W : World S v α) (z x) : W.Keeps z x (∅ : Gates F) := by simp [Keeps]

lemma keeps_insert : W.Keeps z x (insert f s) ↔ W.Steep z x f ∧ W.Keeps z x s := by simp [Keeps]

lemma keeps_singleton : W.Keeps z x {f} ↔ W.Steep z x f := by simp [Keeps]

lemma Keeps.insert (h : W.Keeps z x s) (hf : W.Steep z x f) : W.Keeps z x (insert f s) :=
  keeps_insert.mpr ⟨hf,h⟩

lemma Guard.insert (h : W.Guard z s) (hf : W.Steep z x f) : W.Guard z (insert f s) := by
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl|hg
  · exact ⟨x,hf⟩
  · exact h g hg

lemma Keeps.capture (h : W.Keeps z x s) :
    ∃ T : Lines F, W.Tapped F z T ∧ ∀ ⦃w⦄, W.Tapped F w T → W.Keeps w x s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Tapped], fun _ _ => keeps_empty _ _ _⟩
  | @insert f s _ ih =>
    obtain ⟨⟨a,ha⟩,g⟩ := keeps_insert.mp h
    obtain ⟨T,hT,q⟩ := ih g
    exact ⟨_,hT.insert ha,fun _ hw =>
      (q (fun _ hp => hw _ (Finset.mem_insert_of_mem hp))).insert ⟨a,hw _ (by simp)⟩⟩

lemma Tap.steep_lower {a b} (h : W.Tap z (plot F (f.line x a))) (g : b ≤ a) :
    W.Tap z (plot F (f.line x b)) :=
  h.weaken (Eventually.of_forall fun _ => ⟨rfl, sub_le_sub g le_rfl⟩)

lemma Steep.sub (h : W.Steep z x f) (g : W.Steep w x f) :
    W.Steep (z-w) x f :=
  let ⟨a,ha⟩ := h
  let ⟨b,hb⟩ := g
  ⟨min a b,(ha.steep_lower (min_le_left ..)).sub (hb.steep_lower (min_le_right ..))⟩

lemma Steep.neg (h : W.Steep z x f) : W.Steep (-z) x f :=
  let ⟨a,ha⟩ := h
  ⟨a,ha.neg⟩

lemma Steep.add (h : W.Steep z x f) (g : W.Steep w x f) : W.Steep (z+w) x f := by
  simpa using h.sub g.neg

lemma Keeps.add (h : W.Keeps z x s) (g : W.Keeps w x s) : W.Keeps (z+w) x s :=
  fun _ hf => (h _ hf).add (g _ hf)

lemma Keeps.sub (h : W.Keeps z x s) (g : W.Keeps w x s) : W.Keeps (z-w) x s :=
  fun _ hf => (h _ hf).sub (g _ hf)

lemma keeps_zero (W : World S v α) (x) (s : Gates F) : W.Keeps 0 x s :=
  fun _ _ => ⟨0,W.tap_zero _⟩

/-- Moving the fence. -/
abbrev fence (f : Fence F) (b : ℝ) : Fence F := ⟨f.u,b,f.ne⟩

lemma steep_scalar (W : World S v α) (x) (r : L) {f : Fence F} (hb : 0 ≤ f.b) :
    W.Steep (algebraMap L _ r) x f := by
  obtain ⟨a,ha⟩ := exp_bound ‖r‖
  exact ⟨a,W.tap_scalar r (Eventually.of_forall fun n => ha.trans (Real.exp_le_exp.mpr (by
    change -a ≤ -(a-n*f.b)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
     have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q3 q4
     have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (@Cash.Rules.natNonneg ℝ q2 n)
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre f.b 1 Cash.Proof.eps))
     have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 f.b) q7 q8
     have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 hb
     have q11 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre f.b 1 Cash.Proof.eps)
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q11) rfl
     have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q13
     have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre f.b 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q2 f.b) q12) q15
     have q17 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre f.b 1 Cash.Proof.eps)))
     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q16 q17
     have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre f.b 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q20 := Cash.Proof.both _ _ _ _ _ _ _ q19 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q22 := Cash.Proof.both _ _ _ _ _ _ _ q15 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q23 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q18 q20) q22
     have q24 := Cash.Proof.normSub _ _ _ _ _ q14 q23 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q21 (@Cash.Proof.azr ℝ _ _))
     have q27 := fun (q1 : ¬-a ≤ -(a - Nat.cast n * f.b)) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (Cash.Proof.negLE _ _ _ q1) :); have q26 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
       (Cash.Proof.hmul _ _ _ _ _ q6 q10 q12) q25 q15 :); (Cash.Proof.hfalse q26 :)
     exact Classical.byContradiction q27))))⟩

lemma steep_mul {a b} (h : W.Steep z x (fence f a)) (g : W.Steep w x (fence f b))
    (le : a + b ≤ f.b) : W.Steep (z*w) x f := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  refine ⟨c+d, (Tap.mul (x := fun n => F.site (f.loc x n))
    (a := fun n => c-n*a) (b := fun n => d-n*b) hc hd).weaken ?_⟩
  exact Eventually.of_forall fun n => ⟨rfl,by change c+d-n*f.b ≤ c-n*a+(d-n*b); (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                 have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                 have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                                                                 have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q3 q4
                                                                                 have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (@Cash.Rules.natNonneg ℝ q2 n)
                                                                                 let q7 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                                 have q8 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                 have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.aj ℝ _ _ _)) q10
                                                                                 let q12 := Cash.Proof.pre f.b 1 Cash.Proof.eps
                                                                                 have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                                                                 have q14 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                   (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                                                 have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 f.b) q11 (Cash.Proof.right0 _ _ _ _ _ q13 q14)
                                                                                 have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 le
                                                                                 have q17 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q7)
                                                                                 have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                                                                 have q19 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q12)
                                                                                 have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                                                 have q21 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                 have q22 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                                                 have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q22) rfl
                                                                                 have q24 := Cash.Proof.mulR _ _ _ _ _ _ q21 q23 (@Cash.Proof.aj ℝ _ _ _)
                                                                                 let q25 := Cash.Proof.pre (Nat.cast n) 1 q7
                                                                                 have q26 := @Cash.Proof.cLeaf ℝ q2 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ a _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normAtom ℝ _ a)
                                                                                   (@Cash.Proof.mLeaf ℝ _ _ q7 _ _ _ _ q17 rfl)) q26
                                                                                 let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)
                                                                                 have q29 := @Cash.Proof.ajs ℝ q2 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
                                                                                 have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c) q27 q29
                                                                                 let q31 := Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                                                 have q32 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ b _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normAtom ℝ _ b)
                                                                                   (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q22) rfl)) q32
                                                                                 let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)
                                                                                 have q35 := @Cash.Proof.ajs ℝ q2 q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                                                                                 have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q33 q35
                                                                                 have q37 := Cash.Proof.normAdd _ _ _ _ _ q30 q36 (@Cash.Proof.left1 ℝ _ _ q28 _ _ _ (@Cash.Proof.right1 ℝ _ _ q34 q28 _ _ (@Cash.Proof.aj ℝ _ q28 q34)
                                                                                   (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                 have q38 := @Cash.Proof.cLeaf ℝ q2 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 have q39 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 have q40 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q41 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                 have q43 := Cash.Proof.both _ _ _ _ _ _ _ q39 q42 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                 have q44 := Cash.Proof.both _ _ _ _ _ _ _ q38 q43 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                 have q45 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c) (@Cash.Proof.normAtom ℝ q2 d) (@Cash.Proof.aj ℝ q2 q28 q34)
                                                                                 have q46 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 q12) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q2 f.b) q20) q46
                                                                                 let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 q12)
                                                                                 have q49 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node q28 q34) q48
                                                                                 let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                                                                                 let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                                                                                 have q52 := Cash.Proof.right1 _ _ _ _ _ q42 (@Cash.Proof.azr ℝ q2 q51)
                                                                                 have q53 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q48 q50) q51
                                                                                 have q54 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q48 q50) q52 q53
                                                                                 have q55 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q45 q47 q49) (Cash.Proof.normNeg _ _ _ q37 q44) q54
                                                                                 have q58 := fun (q1 : ¬c + d - Nat.cast n * f.b ≤ c - Nat.cast n * a + (d - Nat.cast n * b)) => have q56 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q55
                                                                                   (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q57 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q16 q24) q56
                                                                                   (@Cash.Proof.both ℝ _ _ _ _ q51 _ _ _ (@Cash.Proof.both ℝ _ _ _ q48 q50 _ _ _ q46 q38 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) q39
                                                                                   (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q57 :)
                                                                                 exact Classical.byContradiction q58)⟩

lemma Steep.smul (h : W.Steep z x f) (r : L) : W.Steep (r • z) x f := by
  rw [Algebra.smul_def]
  exact steep_mul (a := 0) (b := f.b) (W.steep_scalar x r le_rfl) h (by simp)

lemma Keeps.smul (h : W.Keeps z x s) (r : L) : W.Keeps (r • z) x s :=
  fun _ hf => (h _ hf).smul r

/-- Some line at this steep location; no control of score. -/
def Contact (W : World S v α) (z : Sig S L α) (x : ℝ) (f : Fence F) :=
  ∃ a : ℕ → ℝ, W.Tap z (plot F (fun n => ⟨f.loc x n,a n⟩))

lemma Steep.contact (h : W.Steep z x f) : W.Contact z x f :=
  let ⟨a,ha⟩ := h
  ⟨fun n => a-n*f.b,ha⟩

lemma Contact.sub (h : W.Contact z x f) (g : W.Contact w x f) : W.Contact (z-w) x f :=
  let ⟨a,ha⟩ := h
  let ⟨b,hb⟩ := g
  ⟨fun n => min (a n) (b n),
    Tap.sub (ha.weaken (Eventually.of_forall fun _ => ⟨rfl,min_le_left ..⟩))
      (hb.weaken (Eventually.of_forall fun _ => ⟨rfl,min_le_right ..⟩))⟩

variable {r : ℝ}

lemma Steep.right (h : W.Steep z x (east F r)) (hx : W.Eval x z)
    {y} (hy : x < y) : W.Eval y z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := h
  have hb' : W.Tap z (fun n => ⟨S.core (n+x), b-n*r⟩) :=
    hb.weaken (Eventually.of_forall fun n =>
      ⟨by change _ = F.site ((east F r).loc x n); rw [east_loc,site_core], le_rfl⟩)
  refine ⟨min a b - (y-x)*r-1, ha.bridge hb' ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (y-x))] with n hn
  let t := (y-x)/n
  have ht : 0 < t := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         let q3 : ℝ := Cash.Proof.pre (Nat.cast n)⁻¹ 1 Cash.Proof.eps
                         have q4 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
                         have q5 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q4 rfl
                         have q6 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
                         have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                         have q8 := Cash.Proof.mulL _ _ _ _ _ _ q5 q7 (@Cash.Proof.ajs ℝ _ _ _)
                         have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ y x _ _ _ (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                           (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 ((Nat.cast n)⁻¹)) q8
                         have q10 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (y - x) (Nat.cast n)) q9
                         have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 q3) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 q3) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q10 q13) (@Cash.Proof.azl ℝ _ _)
                         let q16 := Cash.Proof.pre x 1 Cash.Proof.eps
                         have q17 := @Cash.Proof.cLeaf ℝ q2 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q17
                         have q19 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                         have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q18 q19
                         have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 hy
                         have q24 := fun (q22 : @LT.lt ℝ _ 0 ((Nat.cast n)⁻¹)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((Nat.cast n)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _
                           (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q22
                         let q26 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                         have q27 := @Cash.Proof.cLeaf ℝ q2 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q27
                         have q29 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                         have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q28 q29
                         have q32 := fun (q25 : @LE.le ℝ _ (Nat.cast n) 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 q25
                         have q33 := And.right (@Cash.Rules.inv_rule ℝ q2 (Nat.cast n))
                         have q35 := @Cash.Proof.cLeaf ℝ q2 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q36 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q38 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
                         have q39 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                         have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (Cash.Proof.normNeg _ _ _ q20 q37) (Cash.Proof.right0 _ _ _ _ _ q38 q39)
                         have q41 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 hn
                         have q42 := Cash.Proof.hadd _ _ _ _ _ q21 q41 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q35 (@Cash.Proof.azr ℝ _ _)) q36 (@Cash.Proof.azr ℝ _ _))
                         have q43 := @Cash.Proof.cLeaf ℝ q2 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q45 := fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)) => have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q42 q43 :); (Cash.Proof.hfalse q44 :)
                         have q46 := Or.resolve_right (Or.imp q24 q32 (And.left (And.right q33))) q45
                         have q48 := fun (q1 : ¬0 < t) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (Cash.Proof.negLT _ _ _ q1) :); have q47 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15
                           (Cash.Proof.hmul _ _ _ _ _ q21 q46 q8) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q47 :)
                         exact Classical.byContradiction q48)
  have hg : t < 1 := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q5 := Cash.Proof.both _ _ _ _ _ _ _ q3 q4 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ y x _ _ _ (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                           (@Cash.Proof.ajs ℝ _ _ _)) q5
                         have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q6 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                         have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 hn
                         have q11 := fun (q9 : @LT.lt ℝ _ 0 ((Nat.cast n)⁻¹)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                           (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q9
                         have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q13
                         let q15 : ℝ := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                         have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q14 (@Cash.Proof.azl ℝ q2 q15)
                         have q18 := fun (q12 : @LE.le ℝ _ (Nat.cast n) 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 q12
                         have q19 := And.right (@Cash.Rules.inv_rule ℝ q2 (Nat.cast n))
                         have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q21
                         have q23 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                         have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q22 q23
                         have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 hy
                         have q26 := Cash.Proof.hadd _ _ _ _ _ q25 q8 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q3 (@Cash.Proof.azr ℝ _ _)) q4 (@Cash.Proof.azr ℝ _ _))
                         have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q29 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.ge q15) => have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q26 q27 :); (Cash.Proof.hfalse q28 :)
                         have q30 := Or.resolve_right (Or.imp q11 q18 (And.left (And.right q19))) q29
                         let q31 : ℝ := Cash.Proof.pre (Nat.cast n)⁻¹ 1 Cash.Proof.eps
                         have q32 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q31)
                         have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                         have q34 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q31)
                         have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                         let q36 := Cash.Proof.pre (Nat.cast n) 1 q31
                         have q37 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 q31))
                         have q38 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q31)
                         have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 rfl
                         have q40 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q35 q33 q37) q39 (@Cash.Proof.ajs ℝ _ _ _)
                         have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
                         have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                         have q43 := Cash.Proof.mulL _ _ _ _ _ _ q41 q42 (@Cash.Proof.ajs ℝ _ _ _)
                         have q44 := Cash.Proof.normMul _ _ _ _ _ q24 (@Cash.Proof.normAtom ℝ q2 ((Nat.cast n)⁻¹)) q43
                         have q45 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (y - x) (Nat.cast n)) q44
                         have q46 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q46
                         have q48 := Cash.Proof.normSub _ _ _ _ _ q45 q47 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                         have q52 := fun (q50 : @Eq ℝ (Nat.cast n) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q50
                         have q54 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q2 ((Nat.cast n)⁻¹)) q35
                         have q56 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
                         have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q55 q54) q56
                         have q59 := fun (q53 : HMul.hMul (α := ℝ) (Nat.cast n) (Nat.cast n)⁻¹ = OfNat.ofNat (nat_lit 1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q57 q53
                         have q60 := Or.imp q52 q59 (And.right (And.right (And.right q19)))
                         have q63 := fun (q61 : Cash.Proof.Holds Cash.Proof.Kind.eq q15) => have q62 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q61 q26 q27 :); (Cash.Proof.hfalse q62 :)
                         have q66 := fun (q1 : ¬t < 1) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 (Cash.Proof.negLT _ _ _ q1) :); have q64 := (Cash.Proof.hadd _ _ _ _ _ q49 (Or.resolve_left q60 q63)
                           (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                           have q65 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q30 q40) q64 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                           (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q54 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q65 :)
                         exact Classical.byContradiction q66)
  have he : t*n = y-x := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := t * Nat.cast n
                             let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             let q5 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                             have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) q6
                             have q8 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q7 q8
                             have q11 := fun (q3 : @Eq ℝ (Nat.cast n) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 q3
                             let q13 : ℝ := Cash.Proof.pre (Nat.cast n)⁻¹ 1 Cash.Proof.eps
                             have q14 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
                             have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                             have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q4 ((Nat.cast n)⁻¹)) q15
                             let q17 := Cash.Proof.pre (Nat.cast n) 1 q13
                             have q18 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q16 q18) (@Cash.Proof.aj ℝ _ _ _)
                             have q21 := fun (q12 : HMul.hMul (α := ℝ) (Nat.cast n) (Nat.cast n)⁻¹ = OfNat.ofNat (nat_lit 1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q12
                             have q22 := And.right (@Cash.Rules.inv_rule ℝ q4 (Nat.cast n))
                             have q23 := Or.imp q11 q21 (And.right (And.right (And.right q22)))
                             let q25 := Cash.Proof.pre x 1 Cash.Proof.eps
                             have q26 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q27 := Cash.Proof.pre y 1 Cash.Proof.eps
                             have q28 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q29 := Cash.Proof.both _ _ _ _ _ _ _ q26 q28 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ y x _ _ _ (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                               (@Cash.Proof.ajs ℝ _ _ _)) q29
                             have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) q30 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                             have q32 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 hn
                             have q33 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q33
                             let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                             let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                             have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 y) q34 (@Cash.Proof.ajs ℝ q4 q35 q36)
                             have q38 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q37 hy
                             have q39 := Cash.Proof.hadd _ _ _ _ _ q32 q38 (@Cash.Proof.both ℝ _ _ _ q36 q35 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q36 _ _ q33 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ q27 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                             have q40 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q42 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) => have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q39 q40 :); (Cash.Proof.hfalse q41 :)
                             have q43 := @Cash.Proof.preR ℝ _ x q17 Cash.Proof.eps q17 1 (@Cash.Proof.epsR ℝ q4 q17)
                             have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 (@Eq.refl Bool true)
                             have q45 := Cash.Proof.preR y _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q17)
                             have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                             let q47 := Cash.Proof.pre x 1 q17
                             let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
                             let q49 := Cash.Proof.pre y 1 q17
                             let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                             have q51 := Cash.Proof.mulR _ _ _ _ _ _ q44 q46 (@Cash.Proof.ajs ℝ q4 q48 q50)
                             have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q25) rfl
                             have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q27) rfl
                             let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                             let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
                             have q56 := Cash.Proof.mulR _ _ _ _ _ _ q52 q53 (@Cash.Proof.aj ℝ q4 q54 q55)
                             let q57 := Cash.Proof.node q50 q54
                             let q58 := Cash.Proof.node q48 q55
                             have q59 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q54 q50) (@Cash.Proof.ajs ℝ q4 q55 q48) (@Cash.Proof.aj ℝ q4 q57 q58)
                             have q60 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q23 q42) (Cash.Proof.mulL _ _ _ _ _ _ q56 q51 q59)
                             have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q49) (@Eq.refl Bool true)
                             have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q25) rfl
                             let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
                             have q64 := Cash.Proof.mulL _ _ _ _ _ _ q61 q62 (@Cash.Proof.aj ℝ q4 q63 q36)
                             have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q47) (@Eq.refl Bool true)
                             have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
                             let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                             have q68 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.aj ℝ q4 q67 q35)
                             let q69 := Cash.Proof.node q63 q36
                             let q70 := Cash.Proof.node q67 q35
                             have q71 := Cash.Proof.mulL _ _ _ _ _ _ q64 q68 (@Cash.Proof.aj ℝ q4 q69 q70)
                             have q73 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
                             have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q73 rfl
                             have q75 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
                             have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                             have q77 := Cash.Proof.mulL _ _ _ _ _ _ q74 q76 (@Cash.Proof.ajs ℝ _ _ _)
                             have q78 := Cash.Proof.normMul _ _ _ _ _ q37 (@Cash.Proof.normAtom ℝ q4 ((Nat.cast n)⁻¹)) q77
                             have q79 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (y - x) (Nat.cast n)) q78
                             have q80 := Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q13)
                             have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL y _ _ _ 1 q80) rfl
                             have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q80) rfl
                             have q83 := Cash.Proof.mulL _ _ _ _ _ _ q81 q82 (@Cash.Proof.aj ℝ q4 q50 q48)
                             have q84 := Cash.Proof.normMul _ _ _ _ _ q79 (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) q83
                             have q85 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q86 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q87 := @Cash.Proof.both ℝ _ q50 q48 q63 q67 Cash.Proof.z Cash.Proof.z Cash.Proof.z q85 q86 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q88 := @Cash.Proof.normNeg ℝ _ q2 (Cash.Proof.node q50 q48) (Cash.Proof.node q63 q67) q84 q87
                             have q89 := Cash.Proof.normSub _ _ _ _ _ q37 q88 (@Cash.Proof.both ℝ _ q36 q35 q63 q67 q69 q70 _ (@Cash.Proof.ajs ℝ _ q36 q63) (@Cash.Proof.ajs ℝ _ q35 q67) (@Cash.Proof.aj ℝ q4 q69 q70))
                             have q90 := fun (q72 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (y - x)) => Cash.Proof.certify _ _ _ _ q89 q72
                             have q93 := fun (q91 : Cash.Proof.cmp Cash.Proof.Kind.gt (y - x) q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ q84 q30 (@Cash.Proof.both ℝ _ q50 q48 q54 q55 q57 q58 _
                               (@Cash.Proof.aj ℝ _ q50 q54) (@Cash.Proof.aj ℝ _ q48 q55) (@Cash.Proof.aj ℝ q4 q57 q58))) q91
                             have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q49) rfl
                             have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q25) rfl
                             have q97 := @Cash.Proof.mulL ℝ _ q63 q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q50 q54 q57 q95 q96 (@Cash.Proof.aj ℝ q4 q50 q54)
                             have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q47) rfl
                             have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
                             have q100 := @Cash.Proof.mulL ℝ _ q67 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q48 q55 q58 q98 q99 (@Cash.Proof.aj ℝ q4 q48 q55)
                             have q101 := @Cash.Proof.mulL ℝ _ q69 q70 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q57 q58 (Cash.Proof.node q57 q58) q97 q100 (@Cash.Proof.aj ℝ q4 q57 q58)
                             have q102 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q60 q71) q101
                             have q103 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q104 := Cash.Proof.both _ _ _ _ _ _ _ q103 q26 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q105 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q106 := Cash.Proof.both _ _ _ _ _ _ _ q105 q28 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q107 := Cash.Proof.both _ _ _ _ _ _ _ q104 q106 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q109 := fun (q94 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q69 q70)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q94 q102 q107)
                             have q112 := fun (q1 : ¬q2 = y - x) => have q110 := (Or.resolve_left (Or.imp q90 q93 (Cash.Proof.neCases _ _ _ q1)) q109 :); have q111 := (Cash.Proof.hadd _ _ _ _ _
                               (Cash.Proof.heqMul _ _ _ q60 q71) q110 q107 :); (Cash.Proof.hfalse q111 :)
                             exact Classical.byContradiction q112)
  exact ⟨t,⟨ht,hg⟩, by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := (1 - t) * x + t * (Nat.cast n + x)
                        let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        let q5 := Cash.Proof.pre x 1 Cash.Proof.eps
                        have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                        have q7 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                        have q8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q7 rfl
                        have q9 := Cash.Proof.mulL _ _ _ _ _ _ q6 q8 (@Cash.Proof.aj ℝ _ _ _)
                        have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ t _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                          (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q4 x) q9
                        have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                        have q12 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                        have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q12) rfl
                        have q14 := Cash.Proof.mulR _ _ _ _ _ _ q11 q13 (@Cash.Proof.aj ℝ _ _ _)
                        have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) (@Cash.Proof.normAdd ℝ _ _ x _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q4 x) (@Cash.Proof.ajs ℝ _ _ _)) q14
                        have q16 := Cash.Proof.normAdd _ _ _ _ _ q10 q15 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                        let q17 := Cash.Proof.pre y 1 Cash.Proof.eps
                        have q18 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 y) q18
                        have q20 := Cash.Proof.normSub _ _ _ _ _ q16 q19 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                        have q21 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt y q2) => Cash.Proof.certify _ _ _ _ q20 q3
                        have q23 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q24 := Cash.Proof.pre t 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                        have q25 := @Cash.Proof.cLeaf ℝ q4 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q26 := Cash.Proof.both _ _ _ _ _ _ _ q23 q25 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                        have q28 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q27
                        have q29 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) (Cash.Proof.node q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17))
                        have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 y) (Cash.Proof.normNeg _ _ _ q16 q26) (Cash.Proof.right1 _ _ _ _ _ q28 q29)
                        have q31 := fun (q22 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 y) => Cash.Proof.certify _ _ _ _ q30 q22
                        let q33 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                        have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ y x _ _ _ (@Cash.Proof.normAtom ℝ q4 y) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ q4 x) q23) (@Cash.Proof.ajs ℝ _ _ _))
                          (@Cash.Proof.normNeg ℝ _ _ _ q27 (@Cash.Proof.normMul ℝ _ t _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) (@Cash.Proof.normAtom ℝ _ _) q13) q25) (@Cash.Proof.left1 ℝ _ _ _ q27 _ _ q28 q29)
                        have q35 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q34 he
                        have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                        have q37 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) q33
                        have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q24) rfl
                        have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q17) rfl
                        have q40 := Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@Cash.Proof.aj ℝ _ _ _)
                        have q41 := Cash.Proof.heqMul _ _ _ q35 (Cash.Proof.mulL _ _ _ _ _ _ q36 q40 q37)
                        have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                        have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q24) rfl
                        have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q17) rfl
                        have q45 := @Cash.Proof.aj ℝ q4 q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
                        have q46 := Cash.Proof.mulL _ _ _ _ _ _ q42 (Cash.Proof.mulL _ _ _ _ _ _ q43 q44 q45) q29
                        have q48 := fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) q33)) => have q47 := (Cash.Proof.hadd _ _ _ _ _ q32 (Cash.Proof.heqMul _ _ _ q41 q46)
                          (@Cash.Proof.both ℝ _ _ q33 _ _ _ _ _ q23 (@Cash.Proof.both ℝ _ _ _ q27 _ _ _ _ q25 (@Cash.Proof.cLeaf ℝ _ q17 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
                          (Cash.Proof.hfalse q47 :)
                        have q51 := fun (q1 : ¬y = q2) => have q49 := (Or.resolve_left (Or.imp q21 q31 (Cash.Proof.neCases _ _ _ q1)) q48 :); have q50 := (Cash.Proof.hadd _ _ _ _ _ q49 q41 (@Cash.Proof.both ℝ _ _ _ _ q33 _ _ _
                          (@Cash.Proof.cLeaf ℝ _ q5 _ _ rfl) (@Cash.Proof.both ℝ _ q27 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q24 _ _ rfl) q18 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
                          (Cash.Proof.hfalse q50 :)
                        exact Classical.byContradiction q51), by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                  have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  let q4 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)
                                                                  have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q3 (@Cash.Proof.azr ℝ q2 q4)
                                                                  have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 ht
                                                                  have q7 := And.left (And.right (@Cash.Rules.min_rule ℝ q2 a b))
                                                                  let q8 := Cash.Proof.pre (min a b) 1 Cash.Proof.eps
                                                                  have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (min a b)) q9
                                                                  let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                                  have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) q11
                                                                  have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q10 q12
                                                                  have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 q7
                                                                  have q15 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                                  have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q15) rfl
                                                                  have q17 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q8)
                                                                  have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                                                  have q19 := Cash.Proof.mulR _ _ _ _ _ _ q16 q18 (@Cash.Proof.ajs ℝ _ _ _)
                                                                  have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q20
                                                                  let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)
                                                                  have q23 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q22
                                                                  have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q21 q23
                                                                  have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 hg
                                                                  let q26 := Cash.Proof.pre x 1 Cash.Proof.eps
                                                                  have q27 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q26)
                                                                  have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                                                  let q29 := Cash.Proof.pre y 1 Cash.Proof.eps
                                                                  have q30 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q29)
                                                                  have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                                                  have q32 := Cash.Proof.mulL _ _ _ _ _ _ q28 q31 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ y x _ _ _ (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x)
                                                                    (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 r) q32
                                                                  let q34 := Cash.Proof.pre r 1 q26
                                                                  have q35 := @Cash.Proof.cLeaf ℝ q2 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  let q36 := Cash.Proof.pre r 1 q29
                                                                  have q37 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q38 := Cash.Proof.both _ _ _ _ _ _ _ q35 q37 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (min a b)) (Cash.Proof.normNeg _ _ _ q33 q38) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                                    (@Cash.Proof.aj ℝ _ _ _))
                                                                  have q40 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q40
                                                                  have q42 := Cash.Proof.normSub _ _ _ _ _ q39 q41 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                  let q43 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                  have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q43) rfl
                                                                  have q45 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q43)
                                                                  have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q45 rfl
                                                                  have q47 := Cash.Proof.mulL _ _ _ _ _ _ q44 q46 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q48 := Cash.Proof.normMul _ _ _ _ _ q24 (@Cash.Proof.normAtom ℝ q2 a) q47
                                                                  have q49 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                                  have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q49) rfl
                                                                  have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q2 r) q50
                                                                  let q52 := Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                                  have q53 := @Cash.Proof.cLeaf ℝ q2 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (Cash.Proof.normNeg _ _ _ q51 q53) (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q55 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q52)
                                                                  have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q55 rfl
                                                                  let q57 := Cash.Proof.pre t 1 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                                  let q58 := Cash.Proof.pre t 1 q52
                                                                  let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
                                                                  have q60 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) q59
                                                                  have q61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q54 (Cash.Proof.mulR _ _ _ _ _ _ q16 q56 q60)
                                                                  have q62 := Cash.Proof.normAdd _ _ _ _ _ q48 q61 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q59 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ q59) (@Cash.Proof.aj ℝ _ _ _))
                                                                    (@Cash.Proof.aj ℝ _ _ _))
                                                                  have q63 := @Cash.Proof.cLeaf ℝ q2 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q64 := @Cash.Proof.cLeaf ℝ q2 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q65 := @Cash.Proof.cLeaf ℝ q2 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  let q66 := Cash.Proof.pre t 1 q43
                                                                  have q67 := @Cash.Proof.cLeaf ℝ q2 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
                                                                  let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
                                                                  have q70 := @Cash.Proof.both ℝ _ q59 q68 q69 (Cash.Proof.leaf ⟨1, 0, 0⟩ q66) Cash.Proof.z Cash.Proof.z Cash.Proof.z q65 q67 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q71 := Cash.Proof.both _ _ _ _ _ _ _ q70 q64 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q72 := Cash.Proof.both _ _ _ _ _ _ _ q63 q71 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q73 := Cash.Proof.normSub _ _ _ _ _ q42 (Cash.Proof.normNeg _ _ _ q62 q72) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                                    (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                  let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                                                                  have q76 := Cash.Proof.right0 _ _ _ _ _ q40 (@Cash.Proof.azl ℝ q2 q75)
                                                                  let q77 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                                                                  have q78 := Cash.Proof.right0 _ _ _ _ _ q76 (@Cash.Proof.aj ℝ q2 q75 q77)
                                                                  let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
                                                                  let q80 := Cash.Proof.node q69 (Cash.Proof.leaf ⟨1, 0, 0⟩ q66)
                                                                  let q81 := Cash.Proof.node q79 q22
                                                                  have q82 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q22 q79) (@Cash.Proof.aj ℝ q2 q80 q81)
                                                                  have q83 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q75 q77) (Cash.Proof.node q80 q81)
                                                                  have q85 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                                                  have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q85) rfl
                                                                  have q87 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q86
                                                                  let q88 := Cash.Proof.pre t 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                                                  have q89 := @Cash.Proof.cLeaf ℝ q2 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q90 := @Cash.Proof.cLeaf ℝ q2 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q90
                                                                  have q92 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                                                                  have q93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q91 q92
                                                                  have q94 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (Cash.Proof.leaf ⟨1, 0, 0⟩ q29)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q88)
                                                                  have q95 := Cash.Proof.normSub _ _ _ _ _ q93 (Cash.Proof.normNeg _ _ _ q87 q89) q94
                                                                  have q96 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q95 he
                                                                  have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q88) rfl
                                                                  have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q26) rfl
                                                                  have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q29) rfl
                                                                  have q100 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
                                                                  have q101 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q88) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29))
                                                                  have q102 := Cash.Proof.mulL _ _ _ _ _ _ q97 (Cash.Proof.mulL _ _ _ _ _ _ q98 q99 q100) q101
                                                                  have q103 := Cash.Proof.preL t _ _ _ 1 (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q49)
                                                                  have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                                                                  have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                                                  have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
                                                                  have q107 := Cash.Proof.mulL _ _ _ _ _ _ q105 q106 (@Cash.Proof.aj ℝ _ q75 _)
                                                                  have q108 := @Cash.Proof.ajs ℝ q2 q69 (Cash.Proof.node q75 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36))
                                                                  have q109 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q96 q102) (Cash.Proof.mulL _ _ _ _ _ _ q104 q107 q108)
                                                                  have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q58) (@Eq.refl Bool true)
                                                                  have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q34) rfl
                                                                  have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q36) rfl
                                                                  have q113 := Cash.Proof.mulL _ _ _ _ _ _ q111 q112 (@Cash.Proof.aj ℝ _ _ _)
                                                                  let q114 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
                                                                  let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                                                                  have q116 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q114 q115) q59
                                                                  have q117 := Cash.Proof.heqMul _ _ _ q109 (Cash.Proof.mulL _ _ _ _ _ _ q113 q110 q116)
                                                                  have q118 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ a _ _ q11 _ (@Cash.Proof.normAtom ℝ q2 a) q10 (@Cash.Proof.ajs ℝ _ _ q11)) (And.left
                                                                    (@Cash.Rules.min_rule ℝ q2 a b))
                                                                  have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q8) rfl
                                                                  let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                                                  have q121 := Cash.Proof.mulR _ _ _ _ _ _ q119 q44 (@Cash.Proof.aj ℝ q2 q11 q120)
                                                                  have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                                                  have q123 := Cash.Proof.mulR _ _ _ _ _ _ q122 q46 (@Cash.Proof.aj ℝ _ _ q68)
                                                                  let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q8)
                                                                  have q125 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q11 q120) (Cash.Proof.node q124 q68)
                                                                  have q126 := Cash.Proof.hmul _ _ _ _ _ q25 q118 (Cash.Proof.mulL _ _ _ _ _ _ q121 q123 q125)
                                                                  have q127 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q126 q6 (@Cash.Proof.left1 ℝ _ _ _ q4 _ _ (@Cash.Proof.aj ℝ _ _ q4) (@Cash.Proof.aj ℝ _ _ _))
                                                                  let q128 := Cash.Proof.node q11 q115
                                                                  have q129 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q115 q11) (@Cash.Proof.aj ℝ q2 q128 q120)
                                                                  let q130 := Cash.Proof.node q128 q120
                                                                  have q131 := Cash.Proof.left1 _ _ _ _ _ q129 (@Cash.Proof.aj ℝ q2 q114 q130)
                                                                  let q132 := Cash.Proof.node q59 q68
                                                                  have q133 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q59 q68) (@Cash.Proof.aj ℝ q2 q124 q132)
                                                                  let q134 := Cash.Proof.node q124 q132
                                                                  have q135 := Cash.Proof.right0 _ _ _ _ _ q133 (@Cash.Proof.aj ℝ q2 q134 q4)
                                                                  have q136 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q114 q130) (Cash.Proof.node q134 q4)
                                                                  have q137 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q117 q127 (Cash.Proof.both _ _ _ _ _ _ _ q131 q135 q136)
                                                                  have q138 := @Cash.Proof.cLeaf ℝ q2 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q139 := @Cash.Proof.cLeaf ℝ q2 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q140 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q141 := Cash.Proof.both _ _ _ _ _ _ _ q9 q140 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q142 := Cash.Proof.both _ _ _ _ _ _ _ q141 q139 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q143 := Cash.Proof.both _ _ _ _ _ _ _ q138 q142 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q144 := @Cash.Proof.cLeaf ℝ q2 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q145 := @Cash.Proof.cLeaf ℝ q2 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q146 := @Cash.Proof.both ℝ _ q69 (Cash.Proof.leaf ⟨1, 0, 0⟩ q66) q59 q68 Cash.Proof.z Cash.Proof.z Cash.Proof.z q144 q145 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q147 := Cash.Proof.right1 _ _ _ _ _ q146 (@Cash.Proof.azr ℝ q2 q124)
                                                                  have q148 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q149 := @Cash.Proof.left1 ℝ _ q79 q22 q4 Cash.Proof.z q79 q148 (@Cash.Proof.azr ℝ q2 q79)
                                                                  have q150 := @Cash.Proof.both ℝ _ q80 q81 q134 q4 q124 q79 (Cash.Proof.node q124 q79) q147 q149 (@Cash.Proof.aj ℝ q2 q124 q79)
                                                                  have q151 := Cash.Proof.both _ _ _ _ _ _ _ q143 q150 (@Cash.Proof.azl ℝ _ _)
                                                                  have q154 := fun (q1 : ¬min a b - (y - x) * r - 1 < (1 - t) * a + t * (b - Nat.cast n * r)) => have q74 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73
                                                                    (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q84 := (Cash.Proof.hadd _ _ _ _ _ q25 q74 (Cash.Proof.both _ _ _ _ _ _ _ q78 q82 q83) :);
                                                                    have q152 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q84 q137 q151 :); have q153 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                                                    (Cash.Proof.hmul _ _ _ _ _ q6 q14 q19) q152 (@Cash.Proof.both ℝ _ _ _ q124 q79 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q64
                                                                    (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q153 :)
                                                                  exact Classical.byContradiction q154)⟩

set_option maxHeartbeats 4000000 in
lemma Steep.left (h : W.Steep z x (west F r)) (hx : W.Eval x z)
    {y} (hy : y < x) : W.Eval y z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := h
  have hb' : W.Tap z (fun n => ⟨S.core (-(n:ℝ)+x), b-n*(-r)⟩) :=
    hb.weaken (Eventually.of_forall fun n =>
      ⟨by change _ = F.site ((west F r).loc x n); rw [west_loc,site_core], le_rfl⟩)
  refine ⟨min a b - (x-y)*(-r)-1, ha.bridge hb' ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (x-y))] with n hn
  let t := (x-y)/n
  have ht : 0 < t := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         let q3 : ℝ := Cash.Proof.pre (Nat.cast n)⁻¹ 1 Cash.Proof.eps
                         have q4 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
                         have q5 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q4 rfl
                         have q6 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
                         have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                         have q8 := Cash.Proof.mulL _ _ _ _ _ _ q5 q7 (@Cash.Proof.ajs ℝ _ _ _)
                         have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ x y _ _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.normNeg ℝ _ y _ _ (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                           (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 ((Nat.cast n)⁻¹)) q8
                         have q10 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (x - y) (Nat.cast n)) q9
                         have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 q3) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 q3) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q10 q13) (@Cash.Proof.azl ℝ _ _)
                         let q16 := Cash.Proof.pre y 1 Cash.Proof.eps
                         have q17 := @Cash.Proof.cLeaf ℝ q2 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q17
                         have q19 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                         have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q18 q19
                         have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 hy
                         have q24 := fun (q22 : @LT.lt ℝ _ 0 ((Nat.cast n)⁻¹)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((Nat.cast n)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _
                           (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q22
                         let q26 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                         have q27 := @Cash.Proof.cLeaf ℝ q2 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q27
                         have q29 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                         have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q28 q29
                         have q32 := fun (q25 : @LE.le ℝ _ (Nat.cast n) 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 q25
                         have q33 := And.right (@Cash.Rules.inv_rule ℝ q2 (Nat.cast n))
                         have q35 := @Cash.Proof.cLeaf ℝ q2 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q36 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q38 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
                         have q39 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                         have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (Cash.Proof.normNeg _ _ _ q20 q37) (Cash.Proof.right0 _ _ _ _ _ q38 q39)
                         have q41 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 hn
                         have q42 := Cash.Proof.hadd _ _ _ _ _ q21 q41 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q35 (@Cash.Proof.azr ℝ _ _)) q36 (@Cash.Proof.azr ℝ _ _))
                         have q43 := @Cash.Proof.cLeaf ℝ q2 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q45 := fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)) => have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q42 q43 :); (Cash.Proof.hfalse q44 :)
                         have q46 := Or.resolve_right (Or.imp q24 q32 (And.left (And.right q33))) q45
                         have q48 := fun (q1 : ¬0 < t) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (Cash.Proof.negLT _ _ _ q1) :); have q47 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15
                           (Cash.Proof.hmul _ _ _ _ _ q21 q46 q8) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q47 :)
                         exact Classical.byContradiction q48)
  have hg : t < 1 := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q5 := Cash.Proof.both _ _ _ _ _ _ _ q3 q4 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ x y _ _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.normNeg ℝ _ y _ _ (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                           (@Cash.Proof.ajs ℝ _ _ _)) q5
                         have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q6 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                         have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 hn
                         have q11 := fun (q9 : @LT.lt ℝ _ 0 ((Nat.cast n)⁻¹)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                           (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q9
                         have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q13
                         let q15 : ℝ := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                         have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q14 (@Cash.Proof.azl ℝ q2 q15)
                         have q18 := fun (q12 : @LE.le ℝ _ (Nat.cast n) 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 q12
                         have q19 := And.right (@Cash.Rules.inv_rule ℝ q2 (Nat.cast n))
                         have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q21
                         have q23 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                         have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q22 q23
                         have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 hy
                         have q26 := Cash.Proof.hadd _ _ _ _ _ q25 q8 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q3 (@Cash.Proof.azr ℝ _ _)) q4 (@Cash.Proof.azr ℝ _ _))
                         have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q29 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.ge q15) => have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q26 q27 :); (Cash.Proof.hfalse q28 :)
                         have q30 := Or.resolve_right (Or.imp q11 q18 (And.left (And.right q19))) q29
                         let q31 : ℝ := Cash.Proof.pre (Nat.cast n)⁻¹ 1 Cash.Proof.eps
                         have q32 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q31)
                         have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                         have q34 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q31)
                         have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                         let q36 := Cash.Proof.pre (Nat.cast n) 1 q31
                         have q37 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 q31))
                         have q38 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q31)
                         have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 rfl
                         have q40 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q35 q33 q37) q39 (@Cash.Proof.ajs ℝ _ _ _)
                         have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
                         have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                         have q43 := Cash.Proof.mulL _ _ _ _ _ _ q41 q42 (@Cash.Proof.ajs ℝ _ _ _)
                         have q44 := Cash.Proof.normMul _ _ _ _ _ q24 (@Cash.Proof.normAtom ℝ q2 ((Nat.cast n)⁻¹)) q43
                         have q45 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (x - y) (Nat.cast n)) q44
                         have q46 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q46
                         have q48 := Cash.Proof.normSub _ _ _ _ _ q45 q47 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                         have q52 := fun (q50 : @Eq ℝ (Nat.cast n) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q50
                         have q54 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q2 ((Nat.cast n)⁻¹)) q35
                         have q56 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
                         have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q55 q54) q56
                         have q59 := fun (q53 : HMul.hMul (α := ℝ) (Nat.cast n) (Nat.cast n)⁻¹ = OfNat.ofNat (nat_lit 1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q57 q53
                         have q60 := Or.imp q52 q59 (And.right (And.right (And.right q19)))
                         have q63 := fun (q61 : Cash.Proof.Holds Cash.Proof.Kind.eq q15) => have q62 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q61 q26 q27 :); (Cash.Proof.hfalse q62 :)
                         have q66 := fun (q1 : ¬t < 1) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 (Cash.Proof.negLT _ _ _ q1) :); have q64 := (Cash.Proof.hadd _ _ _ _ _ q49 (Or.resolve_left q60 q63)
                           (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                           have q65 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q30 q40) q64 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                           (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q54 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q65 :)
                         exact Classical.byContradiction q66)
  have he : t*n = x-y := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := t * Nat.cast n
                             let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             let q5 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                             have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) q6
                             have q8 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q7 q8
                             have q11 := fun (q3 : @Eq ℝ (Nat.cast n) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 q3
                             let q13 : ℝ := Cash.Proof.pre (Nat.cast n)⁻¹ 1 Cash.Proof.eps
                             have q14 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
                             have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                             have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q4 ((Nat.cast n)⁻¹)) q15
                             let q17 := Cash.Proof.pre (Nat.cast n) 1 q13
                             have q18 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q16 q18) (@Cash.Proof.aj ℝ _ _ _)
                             have q21 := fun (q12 : HMul.hMul (α := ℝ) (Nat.cast n) (Nat.cast n)⁻¹ = OfNat.ofNat (nat_lit 1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q12
                             have q22 := And.right (@Cash.Rules.inv_rule ℝ q4 (Nat.cast n))
                             have q23 := Or.imp q11 q21 (And.right (And.right (And.right q22)))
                             let q25 := Cash.Proof.pre y 1 Cash.Proof.eps
                             have q26 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q27 := Cash.Proof.pre x 1 Cash.Proof.eps
                             have q28 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q29 := Cash.Proof.both _ _ _ _ _ _ _ q26 q28 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ x y _ _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.normNeg ℝ _ y _ _ (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                               (@Cash.Proof.ajs ℝ _ _ _)) q29
                             have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) q30 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                             have q32 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 hn
                             have q33 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 y) q33
                             let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                             let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                             have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q34 (@Cash.Proof.ajs ℝ q4 q35 q36)
                             have q38 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q37 hy
                             have q39 := Cash.Proof.hadd _ _ _ _ _ q32 q38 (@Cash.Proof.both ℝ _ _ _ q36 q35 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q36 _ _ q33 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ q27 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                             have q40 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q42 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) => have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q39 q40 :); (Cash.Proof.hfalse q41 :)
                             have q43 := @Cash.Proof.preR ℝ _ y q17 Cash.Proof.eps q17 1 (@Cash.Proof.epsR ℝ q4 q17)
                             have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 (@Eq.refl Bool true)
                             have q45 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q17)
                             have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                             let q47 := Cash.Proof.pre y 1 q17
                             let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
                             let q49 := Cash.Proof.pre x 1 q17
                             let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                             have q51 := Cash.Proof.mulR _ _ _ _ _ _ q44 q46 (@Cash.Proof.ajs ℝ q4 q48 q50)
                             have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q25) rfl
                             have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q27) rfl
                             let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                             let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
                             have q56 := Cash.Proof.mulR _ _ _ _ _ _ q52 q53 (@Cash.Proof.aj ℝ q4 q54 q55)
                             let q57 := Cash.Proof.node q50 q54
                             let q58 := Cash.Proof.node q48 q55
                             have q59 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q54 q50) (@Cash.Proof.ajs ℝ q4 q55 q48) (@Cash.Proof.aj ℝ q4 q57 q58)
                             have q60 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q23 q42) (Cash.Proof.mulL _ _ _ _ _ _ q56 q51 q59)
                             have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q49) (@Eq.refl Bool true)
                             have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q25) rfl
                             let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
                             have q64 := Cash.Proof.mulL _ _ _ _ _ _ q61 q62 (@Cash.Proof.aj ℝ q4 q63 q36)
                             have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q47) (@Eq.refl Bool true)
                             have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
                             let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                             have q68 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.aj ℝ q4 q67 q35)
                             let q69 := Cash.Proof.node q63 q36
                             let q70 := Cash.Proof.node q67 q35
                             have q71 := Cash.Proof.mulL _ _ _ _ _ _ q64 q68 (@Cash.Proof.aj ℝ q4 q69 q70)
                             have q73 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
                             have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q73 rfl
                             have q75 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
                             have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                             have q77 := Cash.Proof.mulL _ _ _ _ _ _ q74 q76 (@Cash.Proof.ajs ℝ _ _ _)
                             have q78 := Cash.Proof.normMul _ _ _ _ _ q37 (@Cash.Proof.normAtom ℝ q4 ((Nat.cast n)⁻¹)) q77
                             have q79 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (x - y) (Nat.cast n)) q78
                             have q80 := Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q13)
                             have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q80) rfl
                             have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL y _ _ _ 1 q80) rfl
                             have q83 := Cash.Proof.mulL _ _ _ _ _ _ q81 q82 (@Cash.Proof.aj ℝ q4 q50 q48)
                             have q84 := Cash.Proof.normMul _ _ _ _ _ q79 (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) q83
                             have q85 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q86 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q87 := @Cash.Proof.both ℝ _ q50 q48 q63 q67 Cash.Proof.z Cash.Proof.z Cash.Proof.z q85 q86 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q88 := @Cash.Proof.normNeg ℝ _ q2 (Cash.Proof.node q50 q48) (Cash.Proof.node q63 q67) q84 q87
                             have q89 := Cash.Proof.normSub _ _ _ _ _ q37 q88 (@Cash.Proof.both ℝ _ q36 q35 q63 q67 q69 q70 _ (@Cash.Proof.ajs ℝ _ q36 q63) (@Cash.Proof.ajs ℝ _ q35 q67) (@Cash.Proof.aj ℝ q4 q69 q70))
                             have q90 := fun (q72 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (x - y)) => Cash.Proof.certify _ _ _ _ q89 q72
                             have q93 := fun (q91 : Cash.Proof.cmp Cash.Proof.Kind.gt (x - y) q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ q84 q30 (@Cash.Proof.both ℝ _ q50 q48 q54 q55 q57 q58 _
                               (@Cash.Proof.aj ℝ _ q50 q54) (@Cash.Proof.aj ℝ _ q48 q55) (@Cash.Proof.aj ℝ q4 q57 q58))) q91
                             have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q49) rfl
                             have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q25) rfl
                             have q97 := @Cash.Proof.mulL ℝ _ q63 q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q50 q54 q57 q95 q96 (@Cash.Proof.aj ℝ q4 q50 q54)
                             have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q47) rfl
                             have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
                             have q100 := @Cash.Proof.mulL ℝ _ q67 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q48 q55 q58 q98 q99 (@Cash.Proof.aj ℝ q4 q48 q55)
                             have q101 := @Cash.Proof.mulL ℝ _ q69 q70 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q57 q58 (Cash.Proof.node q57 q58) q97 q100 (@Cash.Proof.aj ℝ q4 q57 q58)
                             have q102 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q60 q71) q101
                             have q103 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q104 := Cash.Proof.both _ _ _ _ _ _ _ q103 q26 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q105 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q106 := Cash.Proof.both _ _ _ _ _ _ _ q105 q28 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q107 := Cash.Proof.both _ _ _ _ _ _ _ q104 q106 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q109 := fun (q94 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q69 q70)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q94 q102 q107)
                             have q112 := fun (q1 : ¬q2 = x - y) => have q110 := (Or.resolve_left (Or.imp q90 q93 (Cash.Proof.neCases _ _ _ q1)) q109 :); have q111 := (Cash.Proof.hadd _ _ _ _ _
                               (Cash.Proof.heqMul _ _ _ q60 q71) q110 q107 :); (Cash.Proof.hfalse q111 :)
                             exact Classical.byContradiction q112)
  exact ⟨t,⟨ht,hg⟩, by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := (1 - t) * x + t * (-Nat.cast n + x)
                        let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        let q5 := Cash.Proof.pre x 1 Cash.Proof.eps
                        have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                        have q7 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                        have q8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q7 rfl
                        have q9 := Cash.Proof.mulL _ _ _ _ _ _ q6 q8 (@Cash.Proof.aj ℝ _ _ _)
                        have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ t _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                          (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q4 x) q9
                        have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                        have q12 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                        have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q12) rfl
                        have q14 := Cash.Proof.mulR _ _ _ _ _ _ q11 q13 (@Cash.Proof.aj ℝ _ _ _)
                        have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) (@Cash.Proof.normAdd ℝ _ _ x _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                          (@Cash.Proof.normAtom ℝ q4 x) (@Cash.Proof.ajs ℝ _ _ _)) q14
                        have q16 := Cash.Proof.normAdd _ _ _ _ _ q10 q15 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                        let q17 := Cash.Proof.pre y 1 Cash.Proof.eps
                        have q18 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 y) q18
                        have q20 := Cash.Proof.normSub _ _ _ _ _ q16 q19 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                        have q21 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt y q2) => Cash.Proof.certify _ _ _ _ q20 q3
                        have q23 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q24 := Cash.Proof.pre t 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                        have q25 := @Cash.Proof.cLeaf ℝ q4 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q26 := Cash.Proof.both _ _ _ _ _ _ _ q23 q25 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                        let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                        have q29 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) (Cash.Proof.node q28 q27)
                        have q30 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q27 q28) q29
                        have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 y) (Cash.Proof.normNeg _ _ _ q16 q26) q30
                        have q32 := fun (q22 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 y) => Cash.Proof.certify _ _ _ _ q31 q22
                        let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                        let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                        let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                        let q37 := Cash.Proof.node q35 q36
                        let q38 := Cash.Proof.node q34 q37
                        have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q12) rfl
                        have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) q39
                        have q41 := @Cash.Proof.cLeaf ℝ q4 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q42 := @Cash.Proof.left1 ℝ _ q34 q36 q35 q37 q38 (@Cash.Proof.ajs ℝ q4 q36 q35) (@Cash.Proof.aj ℝ q4 q34 q37)
                        have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q19 (@Cash.Proof.aj ℝ q4 q34 q36)
                        have q44 := Cash.Proof.normSub _ _ _ _ _ q43 (Cash.Proof.normNeg _ _ _ q40 q41) q42
                        have q45 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q44 he
                        have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                        have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q24) rfl
                        have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q17) rfl
                        have q49 := Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@Cash.Proof.aj ℝ q4 q28 q27)
                        have q50 := Cash.Proof.heqMul _ _ _ q45 (Cash.Proof.mulL _ _ _ _ _ _ q46 q49 q29)
                        have q52 := fun (q33 : Cash.Proof.Holds Cash.Proof.Kind.gt q38) => have q51 := (Cash.Proof.hadd _ _ _ _ _ q33 q50 (@Cash.Proof.both ℝ _ q34 q37 _ _ _ _ _ q23 (@Cash.Proof.both ℝ _ q35 q36 q28 q27 _ _ _ q25
                          (@Cash.Proof.cLeaf ℝ _ q17 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q51 :)
                        have q55 := fun (q1 : ¬y = q2) => have q53 := (Or.resolve_left (Or.imp q21 q32 (Cash.Proof.neCases _ _ _ q1)) q52 :); have q54 := (Cash.Proof.hadd _ _ _ _ _ q53 q45 (@Cash.Proof.both ℝ _ _ _ q34 q37 _ _ _
                          (@Cash.Proof.cLeaf ℝ _ q5 _ _ rfl) (@Cash.Proof.both ℝ _ q28 q27 q35 q36 _ _ _ q41 q18 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q54 :)
                        exact Classical.byContradiction q55), by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                  have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  let q4 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)
                                                                  have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q3 (@Cash.Proof.azr ℝ q2 q4)
                                                                  have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 ht
                                                                  have q7 := And.left (And.right (@Cash.Rules.min_rule ℝ q2 a b))
                                                                  let q8 := Cash.Proof.pre (min a b) 1 Cash.Proof.eps
                                                                  have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (min a b)) q9
                                                                  let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                                  have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) q11
                                                                  have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q10 q12
                                                                  have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 q7
                                                                  have q15 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                                  have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q15) rfl
                                                                  have q17 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q8)
                                                                  have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                                                  have q19 := Cash.Proof.mulR _ _ _ _ _ _ q16 q18 (@Cash.Proof.ajs ℝ _ _ _)
                                                                  have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q20
                                                                  let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)
                                                                  have q23 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q22
                                                                  have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q21 q23
                                                                  have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 hg
                                                                  have q26 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q26
                                                                  let q28 := Cash.Proof.pre y 1 Cash.Proof.eps
                                                                  have q29 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q28)
                                                                  have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                                  let q31 := Cash.Proof.pre x 1 Cash.Proof.eps
                                                                  have q32 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q31)
                                                                  have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q32 rfl
                                                                  have q34 := Cash.Proof.mulL _ _ _ _ _ _ q30 q33 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ x y _ _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.normNeg ℝ _ y _ _ (@Cash.Proof.normAtom ℝ _ y)
                                                                    (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q27 q34
                                                                  let q36 := Cash.Proof.pre r 1 q28
                                                                  have q37 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  let q38 := Cash.Proof.pre r 1 q31
                                                                  have q39 := @Cash.Proof.cLeaf ℝ q2 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q40 := Cash.Proof.both _ _ _ _ _ _ _ q37 q39 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (min a b)) (Cash.Proof.normNeg _ _ _ q35 q40) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                                    (@Cash.Proof.aj ℝ _ _ _))
                                                                  have q42 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q42
                                                                  have q44 := Cash.Proof.normSub _ _ _ _ _ q41 q43 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                  let q45 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                  have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q45) rfl
                                                                  have q47 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q45)
                                                                  have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q47 rfl
                                                                  have q49 := Cash.Proof.mulL _ _ _ _ _ _ q46 q48 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q50 := Cash.Proof.normMul _ _ _ _ _ q24 (@Cash.Proof.normAtom ℝ q2 a) q49
                                                                  have q51 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                                  have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q51) rfl
                                                                  have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q27 q52
                                                                  let q54 := Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                                  have q55 := @Cash.Proof.cLeaf ℝ q2 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (Cash.Proof.normNeg _ _ _ q53 q55) (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q57 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q54)
                                                                  have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                                                  let q59 := Cash.Proof.pre t 1 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                                  let q60 := Cash.Proof.pre t 1 q54
                                                                  let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                                                                  have q62 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) q61
                                                                  have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q56 (Cash.Proof.mulR _ _ _ _ _ _ q16 q58 q62)
                                                                  have q64 := Cash.Proof.normAdd _ _ _ _ _ q50 q63 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q61 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ q61) (@Cash.Proof.aj ℝ _ _ _))
                                                                    (@Cash.Proof.aj ℝ _ _ _))
                                                                  have q65 := @Cash.Proof.cLeaf ℝ q2 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q66 := @Cash.Proof.cLeaf ℝ q2 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q67 := @Cash.Proof.cLeaf ℝ q2 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  let q68 := Cash.Proof.pre t 1 q45
                                                                  have q69 := @Cash.Proof.cLeaf ℝ q2 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
                                                                  let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
                                                                  let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                                                                  have q73 := @Cash.Proof.both ℝ _ q61 q70 q71 q72 Cash.Proof.z Cash.Proof.z Cash.Proof.z q67 q69 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q74 := Cash.Proof.both _ _ _ _ _ _ _ q73 q66 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q75 := Cash.Proof.both _ _ _ _ _ _ _ q65 q74 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q76 := Cash.Proof.normSub _ _ _ _ _ q44 (Cash.Proof.normNeg _ _ _ q64 q75) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                                    (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                  let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
                                                                  have q79 := Cash.Proof.right0 _ _ _ _ _ q42 (@Cash.Proof.azl ℝ q2 q78)
                                                                  let q80 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
                                                                  have q81 := Cash.Proof.right0 _ _ _ _ _ q79 (@Cash.Proof.aj ℝ q2 q78 q80)
                                                                  let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                                                                  let q83 := Cash.Proof.node q71 q72
                                                                  let q84 := Cash.Proof.node q82 q22
                                                                  have q85 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q22 q82) (@Cash.Proof.aj ℝ q2 q83 q84)
                                                                  have q86 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q78 q80) (Cash.Proof.node q83 q84)
                                                                  have q88 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                                                  have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q88) rfl
                                                                  have q90 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q89
                                                                  let q91 := Cash.Proof.pre t 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                                                  have q92 := @Cash.Proof.cLeaf ℝ q2 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q93 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q93
                                                                  have q95 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
                                                                  have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q94 q95
                                                                  have q97 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q91)
                                                                  have q98 := Cash.Proof.normSub _ _ _ _ _ q96 (Cash.Proof.normNeg _ _ _ q90 q92) q97
                                                                  have q99 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q98 he
                                                                  have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q91) rfl
                                                                  have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q28) rfl
                                                                  have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q31) rfl
                                                                  have q103 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                                                                  have q104 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q91) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31))
                                                                  have q105 := Cash.Proof.mulL _ _ _ _ _ _ q100 (Cash.Proof.mulL _ _ _ _ _ _ q101 q102 q103) q104
                                                                  have q106 := Cash.Proof.preL t _ _ _ 1 (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q51)
                                                                  have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
                                                                  have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                                  have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
                                                                  have q110 := Cash.Proof.mulL _ _ _ _ _ _ q108 q109 (@Cash.Proof.aj ℝ _ _ _)
                                                                  let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                                                                  let q112 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
                                                                  have q113 := @Cash.Proof.ajs ℝ q2 q61 (Cash.Proof.node q111 q112)
                                                                  have q114 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q99 q105) (Cash.Proof.mulL _ _ _ _ _ _ q107 q110 q113)
                                                                  have q115 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ a _ _ q11 _ (@Cash.Proof.normAtom ℝ q2 a) q10 (@Cash.Proof.ajs ℝ _ _ q11)) (And.left
                                                                    (@Cash.Rules.min_rule ℝ q2 a b))
                                                                  have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q8) rfl
                                                                  let q117 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                                                                  have q118 := Cash.Proof.mulR _ _ _ _ _ _ q116 q46 (@Cash.Proof.aj ℝ q2 q11 q117)
                                                                  have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                                                  have q120 := Cash.Proof.mulR _ _ _ _ _ _ q119 q48 (@Cash.Proof.aj ℝ _ _ q70)
                                                                  let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q8)
                                                                  have q122 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q11 q117) (Cash.Proof.node q121 q70)
                                                                  have q123 := Cash.Proof.hmul _ _ _ _ _ q25 q115 (Cash.Proof.mulL _ _ _ _ _ _ q118 q120 q122)
                                                                  have q124 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q123 q6 (@Cash.Proof.left1 ℝ _ _ _ q4 _ _ (@Cash.Proof.aj ℝ _ _ q4) (@Cash.Proof.aj ℝ _ _ _))
                                                                  let q125 := Cash.Proof.node q11 q112
                                                                  have q126 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q112 q11) (@Cash.Proof.aj ℝ q2 q125 q117)
                                                                  let q127 := Cash.Proof.node q125 q117
                                                                  have q128 := Cash.Proof.left1 _ _ _ _ _ q126 (@Cash.Proof.aj ℝ q2 q111 q127)
                                                                  let q129 := Cash.Proof.node q61 q70
                                                                  have q130 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q61 q70) (@Cash.Proof.aj ℝ q2 q121 q129)
                                                                  let q131 := Cash.Proof.node q121 q129
                                                                  have q132 := Cash.Proof.right0 _ _ _ _ _ q130 (@Cash.Proof.aj ℝ q2 q131 q4)
                                                                  have q133 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q111 q127) (Cash.Proof.node q131 q4)
                                                                  have q134 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q114 q124 (Cash.Proof.both _ _ _ _ _ _ _ q128 q132 q133)
                                                                  have q135 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q136 := @Cash.Proof.cLeaf ℝ q2 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q137 := @Cash.Proof.cLeaf ℝ q2 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q138 := Cash.Proof.both _ _ _ _ _ _ _ q9 q137 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q139 := Cash.Proof.both _ _ _ _ _ _ _ q138 q136 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q140 := Cash.Proof.both _ _ _ _ _ _ _ q135 q139 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q141 := @Cash.Proof.cLeaf ℝ q2 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q142 := @Cash.Proof.cLeaf ℝ q2 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q143 := @Cash.Proof.both ℝ _ q71 q72 q61 q70 Cash.Proof.z Cash.Proof.z Cash.Proof.z q141 q142 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                  have q144 := @Cash.Proof.right1 ℝ _ q121 q129 q83 Cash.Proof.z q121 q143 (@Cash.Proof.azr ℝ q2 q121)
                                                                  have q145 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q146 := @Cash.Proof.left1 ℝ _ q82 q22 q4 Cash.Proof.z q82 q145 (@Cash.Proof.azr ℝ q2 q82)
                                                                  have q147 := @Cash.Proof.both ℝ _ q83 q84 q131 q4 q121 q82 (Cash.Proof.node q121 q82) q144 q146 (@Cash.Proof.aj ℝ q2 q121 q82)
                                                                  have q148 := Cash.Proof.both _ _ _ _ _ _ _ q140 q147 (@Cash.Proof.azl ℝ _ _)
                                                                  have q151 := fun (q1 : ¬min a b - (x - y) * -r - 1 < (1 - t) * a + t * (b - Nat.cast n * -r)) => have q77 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q76
                                                                    (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q87 := (Cash.Proof.hadd _ _ _ _ _ q25 q77 (Cash.Proof.both _ _ _ _ _ _ _ q81 q85 q86) :);
                                                                    have q149 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q87 q134 q148 :); have q150 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                                                    (Cash.Proof.hmul _ _ _ _ _ q6 q14 q19) q149 (@Cash.Proof.both ℝ _ _ _ q121 q82 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q66 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
                                                                    (Cash.Proof.hfalse q150 :)
                                                                  exact Classical.byContradiction q151)⟩

end World
end OAI.NumberTheory.RankCircuits.Virtual
