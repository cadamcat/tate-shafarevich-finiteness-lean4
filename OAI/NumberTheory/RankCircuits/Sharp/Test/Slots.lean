-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Rates
public import OAI.NumberTheory.RankCircuits.Spectrum.Test
public import OAI.NumberTheory.RankCircuits.World

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum

/-- Fit positive band containing r into any open neighborhood. -/
lemma reserve_band {r : ℝ} (hr : 0 < r) {U : Set ℝ} (h : IsOpen U) (hu : r ∈ U) :
    ∃ b : Band, b.a < r ∧ r < b.b ∧ Set.Ioo b.a b.b ⊆ U := by
  obtain ⟨a,c,hac,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.mem_nhds hu)
  exact ⟨⟨max a (r/2), c, by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              have q4 := @Cash.Rules.max_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) a (r / 2)
                              have q7 := fun (q1 : ¬0 < max a (r / 2)) => have q3 : ((max a (r / 2)) : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q5 : ((r / 2) : ℝ) ≤ (max a (r / 2)) := ((And.left (And.right q4)) :);
                                (lt_irrefl _ (by linear_combination q3 + (1 / 2) * hr + q5 : (0 : ℝ) < 0) :)
                              exact Classical.byContradiction q7), by (set_option backward.isDefEq.respectTransparency false in
                                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       let q3 := r / 2
                                                                       let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                       have q6 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (max a q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (max a q3)) q6
                                                                       have q8 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max a q3) 1 Cash.Proof.eps))
                                                                       have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q7 q8
                                                                       have q11 := fun (q4 : max a q3 = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 q4
                                                                       have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                       have q14 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q13
                                                                       have q15 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                                       have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q15 rfl
                                                                       have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r) q14 q16
                                                                       have q18 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 r 2) q17) q7 (@Cash.Proof.ajs ℝ _ _ _)
                                                                       have q20 := fun (q12 : max a q3 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 q12
                                                                       have q21 := And.right (And.right (@Cash.Rules.max_rule ℝ q5 a q3))
                                                                       have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q23
                                                                       have q25 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                       have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r) q24 q25
                                                                       have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (And.left hac)
                                                                       have q28 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 c) q28
                                                                       have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (max a q3)) q29 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q33 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 r) q33
                                                                       have q35 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                                                       have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 c) q34 q35
                                                                       have q37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (And.right hac)
                                                                       have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                       have q42 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                                                       have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r) q41 q42
                                                                       have q44 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 hr
                                                                       have q45 := Cash.Proof.hmul _ _ _ _ _ q44 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q16
                                                                       have q46 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                       have q47 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                                                       have q48 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q45 (Cash.Proof.left1 _ _ _ _ _ q46 q47)
                                                                       have q51 := fun (q1 : ¬max a q3 < c) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 (Cash.Proof.negLT _ _ _ q1) :);
                                                                         have q32 := (Cash.Proof.hadd _ _ _ _ _ q27 q31 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                         have q38 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q32 q37 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q33 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) :); have q40 := (fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                                         (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max a q3) 1 Cash.Proof.eps)))) =>
                                                                         have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q38 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q23 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                                                                         (Cash.Proof.hfalse q39 :) :); have q49 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q48 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left
                                                                         (Or.imp q11 q20 q21) q40) q49 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                         (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q50 :)
                                                                       exact Classical.byContradiction q51)⟩,
    max_lt hac.1 (by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have q5 := fun (q1 : ¬r / 2 < r) => have q3 : (r : ℝ) ≤ (r / 2) := ((not_lt.mp q1) :); (lt_irrefl _ (by linear_combination q3 + (1 / 2) * hr : (0 : ℝ) < 0) :)
                      exact Classical.byContradiction q5)), hac.2, fun _ ht => e ⟨(le_max_left ..).trans_lt ht.1,ht.2⟩⟩

namespace Stage

variable {K : Type} [Field K] {R : Stage K} (F : Frame R.S)
  {U : Set F.M} {x : R.A} {P : R.Port}

lemma e_slab (b : Band) (x : R.A) :
    R.p.e F (F.slab b) x = R.slab b.a b.b x := by
  let G := (hdir R.S).f
  rw [R.p.cross_eq (F.slab_tandem G b),G.slab_eq, ← R.p.inter G
    (isCell_half _ (neg_ne_zero.mpr b.pos.ne')) (isCell_half _ b.pos'.ne')]
  rfl

lemma slab_pos {S : Scene} (F : Frame S) (b : Band) : PosBand (F.slab b) := ⟨_,_,b.pos,Set.Subset.rfl⟩

variable {F}

def Port.Stable (P : R.Port) :=
  ∀ (F : Frame R.S) U, IsCell U → ∀ x, P x → P (R.p.e F U x)

lemma Port.stable_bot : (⊥ : R.Port).Stable := by
  intro _ _ _ x hx
  rw [bot_iff.mp hx,map_zero]
  exact Port.zero _

/-- A cell projection belongs if all points with rates
in a closed set containing the cell frequencies belong. -/
lemma Port.Stable.cell (st : P.Stable) (hu : IsCell U) (hp : PosBand U)
    {C : Set ℝ} (hc : IsClosed C) (hC : ∀ q ∈ U, q.fst ∈ C)
    (h : ∀ p : R.Point, p.r ∈ C → P (p.e x)) :
    P (R.p.e F U x) := by
  have on : P.On (R.p.e F U x) := by
    intro p
    change P (R.slice p.i _)
    rw [R.slice_comm _ _ _ hu x]
    by_cases hr : p.r ∈ C
    · exact st F U hu _ (h p hr)
    obtain ⟨b,l,r,e⟩ := reserve_band p.pos hc.isOpen_compl hr
    rw [← (p.loc x).slab_eq b.pos.ne' b.pos'.ne' l r, ← e_slab F,
      R.p.inter F hu (F.slab_cell b),
      show U ∩ F.slab b = ∅ from
         Set.eq_empty_iff_forall_notMem.mpr (fun q hq => e hq.2 (hC q hq.1)),
      R.p.empty]
    exact P.zero
  obtain ⟨a,c,ha,sub⟩ := hp
  let b : Band := ⟨a,max c (a+1),ha,by (set_option backward.isDefEq.respectTransparency false in
                                        have q3 := @Cash.Rules.max_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) c (a + 1)
                                        have q6 := fun (q1 : ¬a < max c (a + 1)) => have q2 : ((max c (a + 1)) : ℝ) ≤ a := ((not_lt.mp q1) :); have q4 : ((a + 1) : ℝ) ≤ (max c (a + 1)) := ((And.left (And.right q3)) :);
                                          (lt_irrefl _ (by linear_combination q2 + q4 : (0 : ℝ) < 0) :)
                                        exact Classical.byContradiction q6)⟩

  have hle : U ⊆ F.slab b :=
    fun _ hq => ⟨(sub hq).1,(sub hq).2.trans_le (le_max_left ..)⟩
  have k := on.slab b.pos b.pos'
  rwa [← e_slab F, R.p.inter F (F.slab_cell b) hu,
    Set.inter_eq_right.mpr hle] at k

lemma Port.Stable.on_iff (st : P.Stable) :
    P.On x ↔ ∀ F U, IsCell U → PosBand U → P (R.p.e F U x) := by
  refine ⟨fun h _ _ hu hp => st.cell hu hp isClosed_univ
    (fun _ _ => Set.mem_univ _) (fun p _ => h p),fun h => on_of_slab ?_⟩
  intro a b ha hb
  let F : Frame R.S := Classical.ofNonempty
  rw [← e_slab F ⟨a,b,ha,hb⟩ x]
  exact h _ _ (F.slab_cell _) (slab_pos ..)

lemma Port.ok.of_band {b : Band} (h : P (R.p.e F (F.slab b) x))
    (p : R.Point) (l : b.a < p.r) (r : p.r < b.b) : P (p.e x) := by
  rw [e_slab] at h
  exact h.of_slab b.pos.ne' b.pos'.ne' l r p.loc

end Stage

end OAI.NumberTheory.RankCircuits.Sharp
