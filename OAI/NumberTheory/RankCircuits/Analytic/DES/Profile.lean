-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Merge
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Pairs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Tally
open scoped BigOperators

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S : Scene} {P : Setup F S}

def recolor (σ : Gal(K/ℚ)) (x : Batch P K) : Batch P K :=
  let f := RingOfIntegers.mapRingHom σ.symm.toAlgHom.toRingHom
  have hi : Function.Injective f :=
    fun _ _ h => Subtype.ext (σ.symm.injective (congrArg Subtype.val h))
  { x with
    signal := fun a l => f (x.signal a l)
    inj := fun _ _ h => x.inj (funext fun l => hi (congrFun h l)) }

variable (ι : K →+* F)

lemma recolor_tag {x : Batch P K} {b : Band} {m : ℕ} (h : x.Tagged ι b m)
    (σ : Gal(K/ℚ)) :
    (recolor σ x).Tagged (paint ι σ) b m :=
  fun l => (h l).map σ.symm.toAlgHom.toRingHom _ (RingHom.ext fun _ =>
    congrArg ι (σ.apply_symm_apply _))

lemma recolor_cube {x : Batch P K} {w} (h : x.Cube w) (σ : Gal(K/ℚ)) :
    (recolor σ x).Cube w :=
  fun a l τ => h a l (τ.comp σ.symm.toAlgHom.toRingHom)

def prior (t : Finset ℝ) (j : ℝ) :=
  insert 0 (t.filter fun i => i < j)

/-- Sale conditions and packets throughout the profile. -/
structure Offered (b : ℝ → Band) (m : ℝ → ℕ) (x : ℝ → Batch P K)
    (c : ℝ → Cut) (t : Finset ℝ) (s w : ℝ) : Prop where
  pos : ∀ i ∈ t, 0 < i
  sorted : Ordered b (insert 0 t)
  ready : ∀ j ∈ t, Ready K b m (prior t j) j (c j) s w
  cube : ∀ i ∈ insert 0 t, (x i).Cube (w+i)
  tag : ∀ i ∈ insert 0 t, (x i).Tagged ι (b i) (m i)

variable {b : ℝ → Band} {m : ℝ → ℕ} {x : ℝ → Batch P K}
    {c : ℝ → Cut} {t : Finset ℝ} {s w : ℝ} {ι}

lemma Offered.drop {j} (h : Offered ι b m x c (insert j t) s w)
    (lt : ∀ i ∈ t, i < j) : Offered ι b m x c t s w where
  pos _ hi := h.pos _ (Finset.mem_insert_of_mem hi)
  sorted := h.sorted.subset (by simp)
  ready i hi := by
    simpa [prior,Finset.filter_insert, (lt i hi).not_gt]
      using h.ready i (Finset.mem_insert_of_mem hi)
  cube _ hi := h.cube _ (by rw [Finset.insert_comm]; exact Finset.mem_insert_of_mem hi)
  tag _ hi := h.tag _ (by rw [Finset.insert_comm]; exact Finset.mem_insert_of_mem hi)

variable [IsGalois ℚ K] [Laws P] [Rebates P] [Spectrum.WAPI]

def tray (s w : ℝ) (x : ℝ → Batch P K) (t : Finset ℝ) :=
  point s (x 0) + ∑ i ∈ t, (point s (x i) + s * paid K w i)

lemma Offered.build (h : Offered ι b m x c t s w) (σ : ℝ → Gal(K/ℚ)) :
    ∃ z : Batch P K,
      z.Cube w ∧
      (∀ i ∈ insert 0 t, z.Tagged (paint ι (σ i)) (b i) (m i)) ∧
      point s z ≤ tray s w x t -
        ∑ p ∈ pairs (insert 0 t), m p.1 * (m p.2 : ℝ) *
          saving ι (c p.2) (b p.1) (b p.2) (σ p.1) (σ p.2) := by
  induction t using Finset.induction_on_max with
  | empty =>
    refine ⟨recolor (σ 0) (x 0), recolor_cube ?_ _, ?_, ?_⟩
    · simpa using h.cube 0 (by simp)
    · simp only [Finset.insert_empty, Finset.mem_singleton, forall_eq]
      exact recolor_tag ι (h.tag 0 (by simp)) _
    simp only [tray, Finset.insert_empty, pairs_singleton, Finset.sum_empty, sub_zero, add_zero]
    exact le_rfl
  | insert j t lt ih =>
    obtain ⟨y,cy,ty,hy⟩ := ih (h.drop lt)
    have r := h.ready j (by simp)
    rw [prior, Finset.filter_insert, if_neg (lt_irrefl j),
      Finset.filter_true_of_mem lt] at r
    obtain ⟨z,cz,tz,hz⟩ := merge ι σ r y (recolor (σ j) (x j))
      cy (recolor_cube (h.cube j (by simp)) _) ty
      (recolor_tag ι (h.tag j (by simp)) _)
    rw [Finset.insert_comm (0:ℝ) j]
    refine ⟨z,cz,tz,hz.trans ?_⟩
    rw [show point s (recolor (σ j) (x j)) = point s (x j) from rfl]
    rw [pairs_add r.above, tray, Finset.sum_insert (show j ∉ t from fun e => (lt j e).false)]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ qi5 _ _ _
     let q2 := point s (x j)
     let q3 := paid K w j
     let q4 := ∑ x_1 ∈ t, (point s (x x_1) + s * paid K w x_1)
     let q5 := ∑ i ∈ insert 0 t, Nat.cast (m (i, j).1) * Nat.cast (m (i, j).2) * saving ι (c (i, j).2) (b (i, j).1) (b (i, j).2) (σ (i, j).1) (σ (i, j).2)
     let q6 := ∑ p ∈ pairs (insert 0 t), Nat.cast (m p.1) * Nat.cast (m p.2) * saving ι (c p.2) (b p.1) (b p.2) (σ p.1) (σ p.2)
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q8 := Cash.Proof.pre (point s (x 0)) 1 Cash.Proof.eps
     let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
     let q10 := Cash.Proof.pre q4 1 Cash.Proof.eps
     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     have q12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (point s (x 0))) (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.aj ℝ q7 q9 q11)
     let q13 := Cash.Proof.pre q6 1 Cash.Proof.eps
     have q14 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) q14
     let q16 := Cash.Proof.node q9 q11
     let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
     have q18 := Cash.Proof.normSub _ _ _ _ _ q12 q15 (@Cash.Proof.ajs ℝ q7 q16 q17)
     let q19 := Cash.Proof.pre (point s y) 1 Cash.Proof.eps
     have q20 := @Cash.Proof.cLeaf ℝ q7 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (point s y)) q20
     have q22 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.node q17 q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
     have q23 := @Cash.Proof.normSub _ q7 (tray s w x t - q6) _ _ _ _ q18 q21 q22
     have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 hy
     let q25 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q26 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q25)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
     have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 s) (@Cash.Proof.normAtom ℝ q7 q3) q27
     have q29 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (point s y)) (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.ajs ℝ _ _ _)
     let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
     let q31 := Cash.Proof.pre s 1 q25
     let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
     let q33 := Cash.Proof.pre q2 1 Cash.Proof.eps
     let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
     let q35 := Cash.Proof.node q30 q32
     have q36 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q30 q32) (@Cash.Proof.aj ℝ q7 q34 q35)
     let q37 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q38 := @Cash.Proof.cLeaf ℝ q7 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q38
     let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
     have q41 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q40 q34) q35
     have q42 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q34 q40) q41
     have q43 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q29 q28 q36) q39 q42
     have q44 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (point s (x 0))) (@Cash.Proof.normAdd ℝ _ _ q4 _ q11 _ (@Cash.Proof.normAdd ℝ _ q2 _ q34 q32 _ (@Cash.Proof.normAtom ℝ q7 q2) q28 (@Cash.Proof.aj ℝ _ q34 q32))
       (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.left1 ℝ _ q34 q32 q11 _ _ (@Cash.Proof.aj ℝ _ q32 q11) (@Cash.Proof.aj ℝ _ q34 _))) (@Cash.Proof.right1 ℝ _ q34 _ q9 _ _ (@Cash.Proof.right1 ℝ _ q32 q11 q9 q16 _
       (@Cash.Proof.aj ℝ q7 q9 q11) (@Cash.Proof.aj ℝ _ q32 q16)) (@Cash.Proof.aj ℝ _ q34 _))
     have q45 := Cash.Proof.normSub _ _ _ _ _ q44 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q5 q6 _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 q6) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.both ℝ _ _ _ q40 q17 _ _ _ q38 q14 (@Cash.Proof.azl ℝ _ _))) (@Cash.Proof.both ℝ _ q34 _ q40 q17 _ _ _ (@Cash.Proof.ajs ℝ q7 q34 q40) (@Cash.Proof.left0 ℝ _ q32 q16 q17 _ _ (@Cash.Proof.aj ℝ _ q32 q17)
       (@Cash.Proof.aj ℝ _ _ q16)) (@Cash.Proof.aj ℝ _ _ _))
     have q46 := @Cash.Proof.cLeaf ℝ q7 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q47 := @Cash.Proof.cLeaf ℝ q7 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q48 := @Cash.Proof.both ℝ _ q40 q34 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) Cash.Proof.z Cash.Proof.z Cash.Proof.z q46 q47 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q49 := @Cash.Proof.cLeaf ℝ q7 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q50 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
     let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     have q53 := @Cash.Proof.both ℝ _ q32 q17 q51 q52 Cash.Proof.z Cash.Proof.z Cash.Proof.z q49 q50 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q54 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q55 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     have q58 := @Cash.Proof.both ℝ _ q9 q11 q56 q57 Cash.Proof.z Cash.Proof.z Cash.Proof.z q54 q55 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q59 := Cash.Proof.both _ _ _ _ _ _ _ q53 q58 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q60 := Cash.Proof.both _ _ _ _ _ _ _ q48 q59 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q61 := @Cash.Proof.right0 ℝ _ q51 q52 q32 Cash.Proof.z q52 q49 (@Cash.Proof.azl ℝ q7 q52)
     let q62 := Cash.Proof.node q56 q57
     have q63 := Cash.Proof.right0 _ _ _ _ _ q61 (@Cash.Proof.aj ℝ q7 q52 q62)
     have q64 := @Cash.Proof.aj ℝ q7 q30 (Cash.Proof.node q52 q62)
     have q65 := Cash.Proof.both _ _ _ _ _ _ _ q48 (Cash.Proof.left1 _ _ _ _ _ q63 q64) (@Cash.Proof.azl ℝ _ _)
     have q66 := Cash.Proof.normSub _ _ _ _ _ q43 (Cash.Proof.normNeg _ _ _ q45 q60) q65
     have q69 := fun (q1 : ¬point s y + q2 + s * q3 - ∑ i ∈ insert 0 t, Nat.cast (m i) * Nat.cast (m j) * saving ι (c j) (b i) (b j) (σ i) (σ j) ≤ point s (x 0) + (q2 + s * q3 + q4) - (q5 + q6)) =>
       have q67 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q66 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q68 := (Cash.Proof.hadd _ _ _ _ _ q24 q67 (@Cash.Proof.both ℝ _ _ _ q30 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q19 _ _ rfl)
       (@Cash.Proof.both ℝ _ q17 q16 q52 q62 _ _ _ q50 q58 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q68 :)
     exact Classical.byContradiction q69)

def south (m : ℕ) (b : Band) := m * b.mu

def spanU (b : ℝ → Band) (m : ℝ → ℕ) (t : Finset ℝ) :=
  ∑ i ∈ insert 0 t, south (m i) (b i)

def rate (K : Type) [Field K] [NumberField K] (b : ℝ → Band) (m : ℝ → ℕ) (t : Finset ℝ) :=
  spanU b m t / finrank ℚ K

variable [Harvest P]

lemma Offered.price (h : Offered ι b m x c t (rate K b m t) w)
    (σ : ℝ → Gal(K/ℚ)) :
    (∑ p ∈ pairs (insert 0 t), m p.1 * (m p.2 : ℝ) *
        saving ι (c p.2) (b p.1) (b p.2) (σ p.1) (σ p.2))
      ≤ tray (rate K b m t) w x t := by
  obtain ⟨z, _, tz, hz⟩ := h.build σ
  let e (i : ↥(insert 0 t : Finset ℝ)) : Entry K := ⟨σ i, b i, m i⟩
  have sep : Separate e := by
    intro i j ne _
    refine Set.disjoint_left.mpr fun a ha hb => ?_
    rcases lt_or_gt_of_ne (Subtype.coe_injective.ne ne) with lt|lt
    · exact (h.sorted.sep _ i.property _ j.property lt).not_gt (hb.1.trans ha.2)
    · exact (h.sorted.sep _ j.property _ i.property lt).not_gt (ha.1.trans hb.2)
  have g := Harvest.highSub z.desk ι e sep z.signal (fun i => tz i i.property)
  have : DeskTheory.mu e = rate K b m t := by
    unfold rate spanU
    rw [div_eq_inv_mul, ← Finset.sum_attach]
    rfl
  rw [this, z.desk.H_inj z.inj] at g
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 _ _ _ _ _
   let q2 := ∑ p ∈ pairs (insert 0 t), Nat.cast (m p.1) * Nat.cast (m p.2) * saving ι (c p.2) (b p.1) (b p.2) (σ p.1) (σ p.2)
   let q3 := rate K b m t
   let q4 := tray q3 w x t
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 := Desk.e z.desk
   let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q8 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
   have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 q6) q9
   have q11 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 q7) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Desk.ht z.desk)) (Cash.Proof.normNeg _ _ _ q10 q11) (@Cash.Proof.ajs ℝ _ _ _)
   have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 g
   have q16 := fun (q14 : 0 < (Batch.N z)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.azr ℝ _ _)) q14
   let q18 := Cash.Proof.pre (Batch.N z) 1 Cash.Proof.eps
   have q19 := @Cash.Proof.cLeaf ℝ q5 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Batch.N z)) q19
   have q21 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q20 q21
   have q24 := fun (q17 : Batch.N z ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 q17
   have q25 := And.right (@Cash.Rules.inv_rule ℝ q5 (Batch.N z))
   have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q28 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
   have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Batch.N z)) q27 q28
   have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (@Batch.N_pos _ K _ qi2 qi3 S P z)
   have q31 := @Cash.Proof.cLeaf ℝ q5 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q33 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q26 q30 q31)
   have q34 := Or.resolve_right (Or.imp q16 q24 (And.left (And.right q25))) q33
   let q35 := Cash.Proof.pre (Batch.N z)⁻¹ 1 Cash.Proof.eps
   have q36 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q35)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q36) (@Eq.refl Bool true)
   have q38 := Cash.Proof.preL (Desk.ht z.desk) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q35)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
   let q40 := Cash.Proof.pre q6 1 q35
   let q41 := Cash.Proof.pre q3 1 q40
   let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
   let q43 := Cash.Proof.pre (Desk.ht z.desk) 1 q35
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q45 := Cash.Proof.mulL _ _ _ _ _ _ q37 q39 (@Cash.Proof.ajs ℝ q5 q42 q44)
   have q46 := @Cash.Rules.div_rule ℝ q5 (Desk.ht z.desk) (Batch.N z)
   have q47 := Eq.trans q46 (@Cash.Proof.normMul ℝ _ _ _ _ _ q44 (@Cash.Proof.normAtom ℝ q5 (Desk.ht z.desk)) (@Cash.Proof.normAtom ℝ _ _) q39)
   have q48 := @Cash.Proof.preL ℝ _ q3 Cash.Proof.eps q40 q40 1 (@Cash.Proof.epsL ℝ q5 q40)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 (@Eq.refl Bool true)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   have q51 := @Cash.Proof.normMul ℝ _ q6 ((Batch.N z)⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (@Cash.Proof.normAtom ℝ q5 q6) (@Cash.Proof.normAtom ℝ q5 ((Batch.N z)⁻¹)) q50
   have q52 := Eq.trans (@Cash.Rules.div_rule ℝ q5 q6 (Batch.N z)) q51
   have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q52 q49
   have q54 := @Cash.Proof.cLeaf ℝ q5 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
   have q56 := @Cash.Proof.normNeg ℝ _ (q3 * (q6 / Batch.N z)) q55 q42 q53 q54
   have q57 := Cash.Proof.normSub _ _ _ _ _ q47 q56 (@Cash.Proof.aj ℝ q5 q44 q42)
   have q58 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q59 := @Cash.Proof.cLeaf ℝ q5 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   have q61 := @Cash.Proof.both ℝ _ q44 q42 q60 q55 Cash.Proof.z Cash.Proof.z Cash.Proof.z q58 q59 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q62 := Cash.Proof.normNeg (Batch.h z - q3 * Batch.e z) _ _ q57 q61
   let q63 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q64 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q64
   let q66 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
   have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q65 (@Cash.Proof.ajs ℝ q5 q67 q68)
   let q70 := Cash.Proof.node q68 q55
   have q71 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q68 q55) (@Cash.Proof.aj ℝ q5 q60 q70)
   have q72 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q60 q70) q67
   have q73 := Cash.Proof.normSub _ _ _ _ _ q69 q62 (Cash.Proof.left0 _ _ _ _ _ q71 q72)
   have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 hz
   have q75 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q76 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
   have q77 := @Cash.Proof.normNeg ℝ _ q4 q67 q76 (@Cash.Proof.normAtom ℝ q5 q4) q75
   let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
   have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q77 (@Cash.Proof.aj ℝ q5 q78 q76)
   have q81 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := @Cash.Proof.left0 ℝ _ q68 q55 q78 Cash.Proof.z q55 q81 (@Cash.Proof.azl ℝ q5 q55)
   have q83 := @Cash.Proof.left1 ℝ _ q60 q70 q78 q55 (Cash.Proof.node q60 q55) q82 (@Cash.Proof.aj ℝ q5 q60 q55)
   have q84 := Cash.Proof.both _ _ _ _ _ _ _ q83 q75 (@Cash.Proof.azr ℝ q5 (Cash.Proof.node q60 q55))
   have q86 := fun (q1 : ¬q2 ≤ q4) => have q80 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q79 (Cash.Proof.negLE _ _ _ q1) :); have q85 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q13 q34 q45) (Cash.Proof.hadd _ _ _ _ _ q74 q80 q84) q61 :); (Cash.Proof.hfalse q85 :)
   exact Classical.byContradiction q86)

open Leaf

lemma Offered.price_avg (h : Offered ι b m x c t (rate K b m t) w)
    (q : ℝ → Prob (Gal(K/ℚ))) :
    (∑ p ∈ pairs (insert 0 t), m p.1 * (m p.2 : ℝ) *
      (q p.1).avg (fun σ => (q p.2).avg (saving ι (c p.2) (b p.1) (b p.2) σ)))
      ≤ tray (rate K b m t) w x t := by
  have g := mix_pairs (insert 0 t) q (fun i j σ τ =>
    -(m i * (m j : ℝ) * saving ι (c j) (b i) (b j) σ τ))
    (c := -tray _ _ _ _) (fun σ => by
      rw [Finset.sum_neg_distrib]
      exact neg_le_neg (h.price σ))
  simpa only [Prob.avg_neg, ← Prob.mul_avg, Finset.sum_neg_distrib, neg_le_neg_iff] using g

end OAI.NumberTheory.RankCircuits.DES
