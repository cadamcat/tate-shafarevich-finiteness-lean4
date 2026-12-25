-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Shape
public import OAI.NumberTheory.RankCircuits.Virtual.Dominated

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

open Momentum MeasureTheory
open scoped RealInnerProductSpace

/-- A west line below all slot windows and wall presentations of them. -/
structure Cage (D : F.Slot → Set C.M) where
  gates : F.Slot → Gates C
  path (s) : Virtual.Path (D s) (gates s)
  r : ℝ
  pos : 0 < r
  warm (s) : west C r ∈ gates s

lemma Cage.nonempty {D : F.Slot → Set C.M} (h : ∀ s, C.Window (D s)) :
    Nonempty (Cage D) := by
  choose b hb using fun s => (h s).bounded
  obtain ⟨r,pos,low⟩ : ∃ r, 0 < r ∧ ∀ s, r ≤ (b s).a :=
    ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x).and
      (eventually_all.mpr fun s => eventually_nhdsWithin_of_eventually_nhds
        (ge_mem_nhds (b s).pos))).exists
  choose g hg using fun s => Virtual.path (h s).cell
  exact ⟨⟨fun s => insert (west C r) (g s),fun s => (hg s).append _
    (fun _ hk => (west_side ..).mpr ((low s).trans_lt (hb s hk).1)),
    r,pos,fun _ => Finset.mem_insert_self ..⟩⟩

namespace Cage
variable {D : F.Slot → Set C.M} (c : Cage D)

variable (C) in
def center (a : ℝ) : Pair C.M := ⟨0,a⟩

variable (n : ℕ)

def walls (s : F.Slot) :=
  insert (center C 0) ((c.gates s).image (fun f => f.line 0 0 n))

lemma higher : ∃ a : ℝ, (n:ℝ) < a ∧ ∀ s p, p ∈ c.walls n s → p.score < a :=
  ((eventually_gt_atTop _).and (eventually_all.mpr fun s =>
    (eventually_all_finset (c.walls n s)).mpr fun _ _ => eventually_gt_atTop _)).exists

/-- Common top tap: very high score but profile nonpositive in
desired windows. -/
def row : Pair C.M :=
  ⟨(-(c.higher n).choose / c.r) • C.H,(c.higher n).choose⟩

lemma high : (n:ℝ) < (c.row n).score := (c.higher n).choose_spec.1

variable (s : F.Slot)

/-- Tap book: row, steep walls, center at score zero. -/
def book : Book C.M where
  row := c.row n
  other := c.walls n s
  strict := (c.higher n).choose_spec.2 s

lemma center_mem : center C 0 ∈ (c.book n s).pairs :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self ..)

lemma wall_mem (f) (h : f ∈ c.gates s) :
    f.line 0 0 n ∈ (c.book n s).pairs :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))

/-- Split specification. The low tap already occurs in the book;
the blank split thus subtracts the rent for exactly the book. -/
def cut : Split C.M where
  B := c.book n s
  lo := center C 0
  strict := (Nat.cast_nonneg n).trans_lt (c.high n)

lemma nonneg (k : C.M) : 0 ≤ (c.book n s).profile k := by
  change 0 ≤ (c.book n s).pairs.sup' _ (fun p => p.profile k)
  have h : 0 ≤ (center C 0).profile k := by simp [center, Pair.profile]
  exact h.trans (Finset.le_sup' (fun p => p.profile k) (c.center_mem n s))

lemma zero (k : C.M) (hk : k ∈ D s) : (c.book n s).profile k = 0 := by
  rw [←(c.path s).eq] at hk
  refine le_antisymm (Finset.sup'_le _ _ (fun p hp => ?_)) (c.nonneg n s k)
  rcases Finset.mem_insert.mp hp with rfl|h
  · have lo := (west_side ..).mp (hk _ (c.warm s))
    change (c.row n).profile k ≤ 0
    simp only [row,Pair.profile,real_inner_smul_left,Frame.inner_H]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @higher S F C D c n
     let q3 := Exists.choose q2
     let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q6 := Cash.Proof.pre c.r 1 Cash.Proof.eps
     have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 c.r) q7
     let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
     have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q8 (@Cash.Proof.azl ℝ q5 q9)
     have q12 := fun (q4 : c.r = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q4
     let q14 := c.r⁻¹
     let q15 := Cash.Proof.pre q14 1 Cash.Proof.eps
     have q16 := Cash.Proof.preL c.r _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q15)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
     have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 c.r) (@Cash.Proof.normAtom ℝ q5 q14) q17
     let q19 := Cash.Proof.pre c.r 1 q15
     have q20 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q18 q20) (@Cash.Proof.aj ℝ _ _ _)
     have q23 := fun (q13 : c.r * q14 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q13
     have q24 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 c.r))
     have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q27 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
     have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 c.r) q26 q27
     have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (@pos S F C D c)
     have q30 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q32 := fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.eq q9) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q25 q29 q30)
     have q33 := Or.resolve_left (Or.imp q12 q23 (And.right (And.right q24))) q32
     let q34 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
     have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q34) rfl
     have q36 := Cash.Proof.preL q14 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q34)
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL c.r _ _ _ 1 q36) (@Eq.refl Bool true)
     let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
     let q39 := Cash.Proof.pre c.r 1 (Cash.Proof.pre q14 1 q34)
     let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     have q41 := Cash.Proof.mulL _ _ _ _ _ _ q35 q37 (@Cash.Proof.ajs ℝ q5 q38 q40)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q39) (@Eq.refl Bool true)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q34) rfl
     let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
     have q45 := @Cash.Proof.aj ℝ q5 q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
     have q46 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q33 q41) (Cash.Proof.mulL _ _ _ _ _ _ q42 q43 q45)
     have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) q47 (@Cash.Proof.azr ℝ q5 q38)
     have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 (@Cash.Rules.natNonneg ℝ q5 n)
     have q50 := @Cash.Proof.cLeaf ℝ q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) q50
     have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q51 (@Cash.Proof.aj ℝ _ _ _)
     have q53 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q52 (And.left (@Exists.choose_spec ℝ _ q2))
     have q54 := Cash.Proof.hadd _ _ _ _ _ q49 q53 (@Cash.Proof.right1 ℝ _ _ _ q38 _ _ q50 (@Cash.Proof.azr ℝ _ _))
     have q57 := fun (q55 : 0 < q14) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q14 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q14) q47 (@Cash.Proof.azr ℝ _ _)) q55
     have q60 := fun (q58 : c.r ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 q58
     have q63 := fun (q61 : Cash.Proof.Holds Cash.Proof.Kind.ge q9) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q61 q29 q30)
     have q64 := Or.resolve_right (Or.imp q57 q60 (And.left q24)) q63
     have q65 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q15)
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
     have q67 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q54 q64 q66
     have q68 := Cash.Proof.preR c.r _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q15)
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q68) (@Eq.refl Bool true)
     have q70 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
     have q71 := Cash.Proof.preL q3 _ _ _ 1 (Cash.Proof.preL q14 _ _ _ 1 q70)
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 (@Eq.refl Bool true)
     have q73 := Cash.Proof.mulR _ _ _ _ _ _ q69 q72 (@Cash.Proof.ajs ℝ _ _ _)
     have q74 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q9 _ (@Cash.Proof.normAtom ℝ _ _) q8 (@Cash.Proof.ajs ℝ _ _ q9)) lo
     have q75 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q67 q74 q73
     let q76 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q77 := @Cash.Proof.cLeaf ℝ q5 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q78 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q77
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q65 rfl
     have q80 := Cash.Proof.normMul _ _ _ _ _ q78 (@Cash.Proof.normAtom ℝ q5 q14) q79
     have q81 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (-q3) c.r) q80
     have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q71 rfl
     have q83 := Cash.Proof.normMul _ _ _ _ _ q81 (@Cash.Proof.normAtom ℝ q5 (WithLp.fst k)) q82
     have q84 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q83 (@Cash.Proof.ajs ℝ _ _ _)
     have q85 := Cash.Proof.normSub _ _ _ _ _ q84 q26 (@Cash.Proof.azr ℝ _ _)
     have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c.r _ _ _ 1 q36) rfl
     have q89 := @Cash.Proof.preR ℝ _ q3 q19 Cash.Proof.eps q19 1 (@Cash.Proof.epsR ℝ q5 q19)
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q89 (@Eq.refl Bool true)
     let q91 := Cash.Proof.pre q3 1 q19
     let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q91
     have q93 := Cash.Proof.mulR _ _ _ _ _ _ q90 q88 (@Cash.Proof.aj ℝ q5 q92 q44)
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q76) rfl
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q34) rfl
     have q96 := Cash.Proof.mulR _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
     have q97 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)) (Cash.Proof.node q92 q44)
     have q98 := Cash.Proof.heqMul _ _ _ q33 (Cash.Proof.mulL _ _ _ _ _ _ q96 q93 q97)
     have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q91) (@Eq.refl Bool true)
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q39) rfl
     let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q91
     have q102 := Cash.Proof.mulL _ _ _ _ _ _ q99 q100 (@Cash.Proof.aj ℝ q5 q101 q40)
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q76) rfl
     have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q34) rfl
     have q105 := Cash.Proof.mulL _ _ _ _ _ _ q103 q104 (@Cash.Proof.aj ℝ _ _ q38)
     have q106 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q101 q40) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q76) q38)
     have q107 := Cash.Proof.heqMul _ _ _ q98 (Cash.Proof.mulL _ _ _ _ _ _ q102 q105 q106)
     have q109 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q110 := @Cash.Proof.cLeaf ℝ q5 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q111 := Cash.Proof.both _ _ _ _ _ _ _ q109 q110 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q113 := fun (q1 : ¬q3 + -q3 / c.r * WithLp.fst k ≤ 0) => have q86 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q85 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q87 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q75 q86
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :); have q108 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q87 q107
       (@Cash.Proof.both ℝ _ q92 _ _ _ q40 q38 _ (@Cash.Proof.right0 ℝ _ q101 q40 q92 _ q40 (@Cash.Proof.cLeaf ℝ _ q91 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q40)) (@Cash.Proof.right0 ℝ _ _ q38 _ _ q38 q77 (@Cash.Proof.azl ℝ _ q38))
       (@Cash.Proof.aj ℝ _ q40 q38)) :); have q112 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 q108 q111 :); (Cash.Proof.hfalse q112 :)
     exact Classical.byContradiction q113)
  · rcases Finset.mem_insert.mp h with rfl|h
    · simp [Pair.profile,center]
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    rw [Fence.line_profile]
    have : ⟪f.u,k⟫ < f.b := hk _ hf
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast n)) q4 q5
     have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℝ q3 n)
     have q8 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ⟪f.u, k⟫ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (⟪f.u, k⟫)) q8
     have q10 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre f.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ⟪f.u, k⟫ 1 Cash.Proof.eps))
     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 f.b) q9 q10
     have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 this
     have q13 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre f.b 1 Cash.Proof.eps)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q13) rfl
     have q15 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre ⟪f.u, k⟫ 1 Cash.Proof.eps)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q15) rfl
     have q17 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre ⟪f.u, k⟫ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre f.b 1 Cash.Proof.eps)))
     have q18 := Cash.Proof.hmul _ _ _ _ _ q7 q12 (Cash.Proof.mulR _ _ _ _ _ _ q16 q14 q17)
     have q19 := @Cash.Proof.mzl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps))
     have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.normAtom ℝ q3 (WithLp.fst k)) q19
     have q21 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre f.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 f.b) q22
     have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (⟪f.u, k⟫)) q23 (@Cash.Proof.aj ℝ _ _ _)
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q13) rfl
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q15) rfl
     have q27 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre ⟪f.u, k⟫ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre f.b 1 Cash.Proof.eps)))
     have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast n)) q24 (Cash.Proof.mulR _ _ _ _ _ _ q26 q25 q27)
     have q29 := Cash.Proof.normAdd _ _ _ _ _ q21 q28 (@Cash.Proof.azl ℝ _ _)
     have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q31 := Cash.Proof.normSub _ _ _ _ _ q29 q30 (@Cash.Proof.azr ℝ _ _)
     have q34 := fun (q1 : ¬0 + 0 * WithLp.fst k + Nat.cast n * (⟪f.u, k⟫ - f.b) ≤ 0) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q33 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q18 q32 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q33 :)
     exact Classical.byContradiction q34)

lemma grow (k : C.M) (f) (hf : f ∈ c.gates s) (h : f.b < ⟪f.u,k⟫) :
    Tendsto (fun z => (c.book z.1 s).profile z.2) (atTop ×ˢ 𝓝 k) atTop :=
  tendsto_atTop_mono (fun z => Finset.le_sup' (fun p => p.profile z.2)
    (c.wall_mem z.1 s f hf)) (escapes _ _ _ h)

variable (a : ℝ)

lemma good (ha : a ≤ n) : TapGood C (c.book n s) (center C a) :=
  ⟨⟨_,c.center_mem n s,rfl⟩,ha.trans_lt (c.high n)⟩

/-- Steep limit of the integrated excess profile of a center tap:
book profile zero inside, grows to infinity a.e. outside. -/
lemma bill (ha : 0 ≤ a) :
    Tendsto (fun i => tapBill C (c.book i s) (center C a)) atTop (𝓝 (a*C.mass (D s))) := by

  have eq : a*C.mass (D s) = ∫ k, (D s).indicator (fun _ => a) k ∂Λ C.M := by
    rw [integral_indicator (c.path s).cell.isOpen.measurableSet,
      setIntegral_const,smul_eq_mul,mul_comm]
    rfl
  rw [eq]
  simp only [tapBill,Pair.profile,center,inner_zero_left,add_zero]
  have near := (c.grow s 0 _ (c.warm s) (by
    rw [inner_zero_right]
    exact neg_neg_of_pos c.pos)).eventually (eventually_ge_atTop a)
  obtain ⟨u,hu,v,hv,h⟩ := eventually_prod_iff.mp near
  obtain ⟨r,rp,ball⟩ := Metric.eventually_nhds_iff.mp hv
  let Tail := {k : C.M | r/2 < ‖k‖}
  refine tendsto_integral_filter_of_dominated_convergence
    (Tail.indicator (fun _ => a))
    (.of_forall fun _ => (continuous_const.max
      (continuous_const.sub (book_cont _))).aestronglyMeasurable) ?_ ?_ ?_
  · refine hu.mono fun i hi => .of_forall fun k => ?_
    by_cases hk : k ∈ Tail
    · rw [indicator_of_mem hk]; (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := Book.profile (book c i s) k
                                 let q3 := a - q2
                                 let q4 := max 0 q3
                                 let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let q7 := |q4|
                                 let q8 := |q4|
                                 let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                 have q10 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q8) q10
                                 let q12 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                 let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                 let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                 have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q11 (@Cash.Proof.ajs ℝ q6 q13 q14)
                                 have q17 := fun (q5 : q7 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q15 q5
                                 have q19 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q19
                                 let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                 have q22 := Cash.Proof.normSub _ _ _ _ _ q20 q11 (@Cash.Proof.ajs ℝ q6 q21 q14)
                                 have q24 := fun (q18 : q7 = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q18
                                 have q25 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q4))
                                 let q28 := max 0 q3
                                 have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q20 (@Cash.Proof.azl ℝ q6 q21)
                                 have q31 := fun (q27 : q28 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 q27
                                 have q33 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q33
                                 let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                 let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                 have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q34 (@Cash.Proof.ajs ℝ q6 q35 q36)
                                 let q38 := Cash.Proof.node q21 q35
                                 have q39 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q35 q21) (@Cash.Proof.aj ℝ q6 q36 q38)
                                 have q41 := fun (q32 : q28 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q37 q20 q39) q32
                                 have q42 := And.right (And.right (@Cash.Rules.max_rule ℝ q6 0 q3))
                                 have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                 have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q44 (@Cash.Proof.azr ℝ q6 q35)
                                 have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 ha
                                 have q47 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q47
                                 have q49 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ q8 _ (@Cash.Rules.realNorm q4) (@Cash.Proof.normAtom ℝ q6 q8)) q48 (@Cash.Proof.aj ℝ _ _ _)
                                 have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q44 (@Cash.Proof.azr ℝ _ _)) (@nonneg S F C D c i s k)
                                 have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q44 (@Cash.Proof.azr ℝ q6 q13)
                                 have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 (And.left (@Cash.Rules.max_rule ℝ q6 0 q3))
                                 have q64 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q65 := Cash.Proof.left1 _ _ _ _ _ q64 (@Cash.Proof.azr ℝ q6 q14)
                                 have q69 := fun (q1 : ¬‖q4‖ ≤ a) => have q50 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q49 (Cash.Proof.negLE _ _ _ q1) :); have q60 := (fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                   (Cash.Proof.node q14 q13)) => have q53 := (fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.eq q21) => have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q50 (@Cash.Proof.hadd ℝ _ _ _ _ q21 q14 q26 q43
                                   (@Cash.Proof.left1 ℝ _ q14 q13 q21 _ q14 q19 (@Cash.Proof.azr ℝ _ q14))) (@Cash.Proof.left0 ℝ _ _ _ q14 _ _ q10 (@Cash.Proof.azl ℝ _ _)) :);
                                   have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 q51 q47 :); (Cash.Proof.hfalse q52 :) :); have q59 := (fun (q54 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q36 q38)) =>
                                   have q55 := (Cash.Proof.hadd _ _ _ _ _ q54 q50 (@Cash.Proof.both ℝ _ q36 q38 _ _ _ q21 _ (@Cash.Proof.aj ℝ _ q36 _) (@Cash.Proof.left1 ℝ _ q21 q35 _ _ q21 q47 (@Cash.Proof.azr ℝ _ q21))
                                   (@Cash.Proof.aj ℝ _ _ q21)) :); have q56 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q55 q26 (@Cash.Proof.both ℝ _ _ q21 q14 q13 q36 _ q36 (@Cash.Proof.left1 ℝ _ q36 _ q14 _ q36 q10
                                   (@Cash.Proof.azr ℝ _ q36)) (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.azr ℝ _ q36)) :); have q58 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q57 q56 q33 :); (Cash.Proof.hfalse q58 :) :); (Or.elim
                                   (Or.imp q31 q41 q42) q53 q59 :) :); have q68 := (fun (q61 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q14 q21)) => have q66 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q50
                                   (Cash.Proof.hadd _ _ _ _ _ q61 q63 q65) (@Cash.Proof.left0 ℝ _ _ _ q14 _ _ q10 (@Cash.Proof.azl ℝ _ _)) :); have q67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 q66 q47 :);
                                   (Cash.Proof.hfalse q67 :) :); (Or.elim (Or.imp q17 q24 (And.right q25)) q60 q68 :)
                                 exact Classical.byContradiction q69)
    · have hk' : dist k 0 < r := by rw [dist_zero_right]; exact (not_lt.mp hk).trans_lt (half_lt_self rp)
      have : a ≤ (c.book i s).profile k := h hi (ball hk')
      rw [indicator_of_notMem hk]; (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := Book.profile (book c i s) k
                                    let q3 := a - q2
                                    let q4 := max 0 q3
                                    let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    let q7 := |q4|
                                    let q8 := |q4|
                                    let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                    have q10 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q8) q10
                                    let q12 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                    let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                    let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                    have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q11 (@Cash.Proof.aj ℝ q6 q13 q14)
                                    have q17 := fun (q5 : q7 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q15 q5
                                    have q19 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q19
                                    let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                    have q22 := Cash.Proof.normSub _ _ _ _ _ q20 q11 (@Cash.Proof.aj ℝ q6 q21 q14)
                                    have q24 := fun (q18 : q7 = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q18
                                    have q25 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q4))
                                    have q27 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q27
                                    have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q28 (@Cash.Proof.aj ℝ _ _ _)
                                    have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 this
                                    let q32 := max 0 q3
                                    have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q20 (@Cash.Proof.azl ℝ q6 q21)
                                    have q35 := fun (q31 : q32 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q33 q31
                                    have q37 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q37
                                    let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                    have q40 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) q39
                                    have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q38 q40
                                    have q42 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q39 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))) q21
                                    have q44 := fun (q36 : q32 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q41 q20 q42) q36
                                    have q45 := And.right (And.right (@Cash.Rules.max_rule ℝ q6 0 q3))
                                    have q49 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                    have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q56 (@Cash.Proof.azr ℝ q6 q13)
                                    have q58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 (And.left (@Cash.Rules.max_rule ℝ q6 0 q3))
                                    have q61 := fun (q1 : ¬‖q4‖ ≤ 0) => have q47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Eq.trans ℝ _ q8 _ (@Cash.Rules.realNorm q4)
                                      (@Cash.Proof.normAtom ℝ q6 q8)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q54 := (fun
                                      (q26 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q13 q14)) => have q48 := (Cash.Proof.hadd _ _ _ _ _ q26 q47 (@Cash.Proof.left1 ℝ _ q13 q14 _ _ q13 (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl)
                                      (@Cash.Proof.azr ℝ _ q13)) :); have q51 := (fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.eq q21) => have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 q48 q49 :); (Cash.Proof.hfalse q50 :) :);
                                      have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q35 q44 q45) q51) q48 (@Cash.Proof.left1 ℝ _ _ q21 q13 _ _ q49 (@Cash.Proof.azr ℝ _ _)) :);
                                      have q53 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q30 q52 (@Cash.Proof.both ℝ _ _ _ q39 _ _ _ _ q37 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q53 :) :);
                                      have q60 := (fun (q55 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q21 q14)) => have q59 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 (@Cash.Proof.hadd ℝ _ _ _ _ _ q21 q55 q47
                                      (@Cash.Proof.left1 ℝ _ q21 q14 _ _ q21 (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azr ℝ _ q21))) q19 :); (Cash.Proof.hfalse q59 :) :); (Or.elim (Or.imp q17 q24 (And.right q25)) q54 q60 :)
                                    exact Classical.byContradiction q61)
  · exact (integrable_indicator_iff
      (measurableSet_lt measurable_const measurable_norm)).mpr
      (integrableOn_const (Λ_tail_lt_top _ (half_pos rp)).ne)

  · filter_upwards [clean (c.gates s)] with k hk
    refine tendsto_const_nhds.congr' ?_
    by_cases hD : k ∈ D s
    · exact .of_forall fun i => by dsimp only; rw [indicator_of_mem hD,c.zero i s k hD,sub_zero,max_eq_right ha]
    obtain ⟨f,hf,ge⟩ : ∃ f ∈ c.gates s, f.b ≤ ⟪f.u,k⟫ := by
      by_contra! all
      apply hD
      rw [←(c.path s).eq]; exact all
    have high : ∀ᶠ i in atTop, a ≤ (c.book i s).profile k :=
      ((c.grow s k f hf (ge.lt_of_ne (hk f hf).symm)).comp
        (tendsto_id.prodMk tendsto_const_nhds)).eventually (eventually_ge_atTop a)
    filter_upwards [high] with i hi
    rw [indicator_of_notMem hD,max_eq_left (sub_nonpos.mpr hi)]

end Cage
end OAI.NumberTheory.EllipticRank.Apex
