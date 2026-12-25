-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Shadow

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Tally
open scoped Topology

def tone (u t : ℝ) := Complex.exp (u * t * Complex.I)

lemma norm_tone (u t : ℝ) : ‖tone u t‖ = 1 := by
  rw [tone,Complex.norm_exp,← Complex.ofReal_mul,Complex.re_ofReal_mul,
    Complex.I_re,mul_zero,exp_zero]

lemma tone_zero (t : ℝ) : tone 0 t = 1 := by simp [tone]

lemma tone_add (u v t : ℝ) : tone (u+v) t = tone u t * tone v t := by
  simp [tone,add_mul,Complex.exp_add]

/-- Probability on positive times. -/
structure Stroke where
  times : Finset ℝ
  wt : ℝ → ℝ
  nn : ∀ i ∈ times, 0 ≤ wt i
  total : (∑ i ∈ times, wt i) = 1

def Stroke.probe (s : Stroke) (u : ℝ) :=
  ∑ i ∈ s.times, s.wt i * tone u i

def Stroke.Ready (s : Stroke) (L B : ℝ) :=
  Gaps L s.times ∧
  ∀ i ∈ s.times, 2 * exp (-i/10) ≤ s.wt i ∧ B * s.wt i ≤ 1


structure Wash (L B : ℝ) where
  stroke : ℕ → Stroke
  ready : ∀ᶠ n in atTop, (stroke n).Ready L B
  fee : Tendsto (fun n => energyFee (stroke n).times (stroke n).wt) atTop (𝓝 0)
  probe (u : ℝ) : Tendsto (fun n => (stroke n).probe u) atTop (𝓝 (if u = 0 then 1 else 0))

namespace Harm

def note (n : ℕ) := 1 / (n+1 : ℝ)

lemma interval (n : ℕ) : ∃ m ≥ n,
    (∑ k ∈ Finset.Ico n m, note k) ∈ Set.Icc (n+1 : ℝ) (n+2) := by
  have ex : ∃ m, (n+1 : ℝ) ≤ ∑ k ∈ Finset.Ico n m, note k := by
    obtain ⟨m,mn,big⟩ := ((eventually_ge_atTop n).and (tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_ge_atTop (n+1 + ∑ k ∈ Finset.range n, note k)))).exists
    refine ⟨m,?_⟩
    rw [Finset.sum_Ico_eq_sub _ mn, le_sub_iff_add_le]
    exact big
  have h := Nat.find_spec ex
  have gt : n < Nat.find ex := by
    by_contra! le
    rw [Finset.Ico_eq_empty_of_le le,Finset.sum_empty] at h
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q3 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (@Cash.Rules.natNonneg ℝ q2 (Nat.find ex))
     have q4 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q6 := Cash.Proof.both _ _ _ _ _ _ _ q4 q5 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q6
     have q8 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)))
     have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q7 q8
     have q10 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
     have q11 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 h) (Cash.Proof.right0 _ _ _ _ _ q4 q10)
     have q12 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (Nat.find ex) n le
     have q13 := @Cash.Proof.normAtom ℝ q2 (Nat.cast (Nat.find ex))
     have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (Nat.find ex)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (Nat.find ex)) 1 Cash.Proof.eps))
     have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (Cash.Proof.normNeg _ _ _ q13 q14) q15
     have q17 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q11 (Cash.Proof.certify _ _ _ _ q16 q12) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
     have q18 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q3 q17 q14
     exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q18))
  refine ⟨_,gt.le,h,?_⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  have small := Nat.find_min ex (show k < Nat.find ex by omega)
  rw [hk,Finset.sum_Ico_succ_top (by omega)]
  have : note k ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                           let q4 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                           have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                           have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q3 q5
                           have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℝ q2 k)
                           have q8 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                           have q9 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q7 q8
                           let q10 : ℝ := Nat.cast k + 1
                           let q11 := q10⁻¹
                           let q12 := Cash.Proof.pre q11 1 Cash.Proof.eps
                           have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q12) (@Eq.refl Bool true)
                           have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 q11) q13
                           have q15 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q15
                           have q17 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 q10) q14) q16 (@Cash.Proof.ajs ℝ _ _ _)
                           have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                           have q20 := Cash.Proof.mulR _ _ _ _ _ _ q19 q13 (@Cash.Proof.aj ℝ _ _ _)
                           have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                           have q22 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q12)
                           have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 (@Eq.refl Bool true)
                           let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
                           let q25 := Cash.Proof.pre (Nat.cast k) 1 q12
                           let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                           have q27 := Cash.Proof.mulR _ _ _ _ _ _ q21 q23 (@Cash.Proof.ajs ℝ q2 q24 q26)
                           have q28 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)) (Cash.Proof.node q26 q24)
                           have q31 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q32 := Cash.Proof.both _ _ _ _ _ _ _ q15 q31 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                           have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) q32
                           let q34 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q24
                           have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q33 (@Cash.Proof.azl ℝ q2 q34)
                           have q37 := fun (q30 : q10 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q35 q30
                           have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 q11)
                             (@Cash.Proof.mulL ℝ _ _ _ _ _ q26 _ q13 q23 (@Cash.Proof.aj ℝ _ _ q26))
                           have q40 := @Cash.Proof.cLeaf ℝ q2 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q41 := @Cash.Proof.cLeaf ℝ q2 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q42 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) Cash.Proof.z Cash.Proof.z Cash.Proof.z q40 q41
                             (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                           have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q39 q42) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                           have q45 := fun (q38 : q10 * q11 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q43 q38
                           have q46 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q10))
                           have q49 := fun (q47 : Cash.Proof.Holds Cash.Proof.Kind.eq q34) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q34 _ _ q47 q9 (@Cash.Proof.both ℝ _ _ q24 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                             (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q4 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)))
                           have q50 := Or.resolve_left (Or.imp q37 q45 (And.right (And.right q46))) q49
                           have q51 := Cash.Proof.hadd _ _ _ _ _ q50 q7 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                           have q53 := fun (q1 : ¬note k ≤ 1) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (Cash.Proof.negLE _ _ _ q1) :); have q29 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q9 q18
                             (Cash.Proof.mulL _ _ _ _ _ _ q20 q27 q28) :); have q52 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q29 q51 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                             (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q40 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q26 q24 _ _ _ _ _ q41 (@Cash.Proof.cLeaf ℝ _ q4 _ _ (@Eq.refl Bool true))
                             (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q52 :)
                           exact Classical.byContradiction q53)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ∑ k ∈ Finset.Ico n k, note k
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre (note k) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (note k)) q6
   have q8 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q7 q8
   have q10 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q9 this
   let q11 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
   have q12 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q13 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) (@Cash.Proof.normOne ℝ q4) q12
   let q14 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q15
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q18 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q17
   have q19 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q17) (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
   have q20 := Cash.Proof.normSub _ _ _ _ _ q13 q16 (Cash.Proof.left0 _ _ _ _ _ q18 q19)
   have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (Cash.Proof.negLE _ _ _ small)
   have q22 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (note k)) (@Cash.Proof.ajs ℝ _ _ _)
   have q23 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q24 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) q25
   let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   have q28 := @Cash.Proof.ajs ℝ q4 q27 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   let q29 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q27
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q31 := Cash.Proof.left0 _ _ _ _ _ q28 (@Cash.Proof.aj ℝ q4 q29 q30)
   have q32 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q29 q30) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q33 := Cash.Proof.normSub _ _ _ _ _ q22 q26 (Cash.Proof.right0 _ _ _ _ _ q31 q32)
   have q35 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q36 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q27
   have q38 := @Cash.Proof.azr ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q27)
   have q39 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q36 q37) q35 q38
   have q41 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q45 := fun (q1 : ¬q2 + note k ≤ Nat.cast n + 2) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q40 := (Cash.Proof.hadd _ _ _ _ _ q21 q34
     (Cash.Proof.both _ _ _ _ _ _ _ q39 q24 q38) :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q40 q43 :); (Cash.Proof.hfalse q44 :)
   exact Classical.byContradiction q45)

def last (n) := (interval n).choose
def span (n) := Finset.Ico n (last n)
def mass (n) := ∑ k ∈ span n, note k

lemma last_ge (n) : n ≤ last n := (interval n).choose_spec.1
lemma mass_ge (n : ℕ) : (n+1 : ℝ) ≤ mass n := (interval n).choose_spec.2.1
lemma mass_le (n) : mass n ≤ n+2 := (interval n).choose_spec.2.2

def slot (a : ℝ) (k : ℕ) := a * (k+1)

variable {a : ℝ}

lemma slot_strict (ha : 0 < a) : StrictMono (slot a) :=
  fun _ _ _ => by (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 qi2 qi3
                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                   have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   let q4 : ℝ := Cash.Proof.pre (Nat.cast qi1) 1 Cash.Proof.eps
                   have q5 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q6 := Cash.Proof.both _ _ _ _ _ _ _ q3 q5 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                   have q7 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast qi1) Cash.Proof.eps) _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q6
                   let q8 : ℝ := Cash.Proof.pre (Nat.cast qi2) 1 Cash.Proof.eps
                   have q9 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4))
                   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast qi2)) q7 q9
                   have q11 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) qi1 qi2 rfl qi3
                   have q12 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q10 q11) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q3 (@Cash.Proof.azl ℝ _ _))
                     (@Cash.Proof.aj ℝ _ _ _))
                   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                   have q14 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q13 q14
                   have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 ha
                   have q17 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q4)
                   have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                   have q19 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q8)
                   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                   have q21 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs ℝ _ _ _)
                   have q22 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q12 q16 q21
                   have q23 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps)
                   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                   have q25 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q4)
                   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                   have q27 := Cash.Proof.mulR _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℝ _ _ _)
                   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q27
                   have q29 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q8)
                   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                   have q31 := Cash.Proof.mulR _ _ _ _ _ _ q24 q30 (@Cash.Proof.ajs ℝ _ _ _)
                   have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast qi2)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q31
                   have q33 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 q8) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q34 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                   have q36 := Cash.Proof.normSub _ _ _ _ _ q28 (Cash.Proof.normNeg _ _ _ q32 q35) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q34 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                   have q39 := fun (q1 : ¬slot a qi1 < slot a qi2) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 (Cash.Proof.negLT _ _ _ q1) :); have q38 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q22 q37
                     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q33 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q38 :)
                   exact Classical.byContradiction q39)

def weight (a : ℝ) (n : ℕ) (i : ℝ) := a / mass n / i

lemma weight_slot (ha : 0 < a) (n k : ℕ) :
    weight a n (slot a k) = note k / mass n := by
  rw [weight,slot,note]
  field_simp

def beat (ha : 0 < a) (n : ℕ) : Stroke where
  times := (span n).image (slot a)
  wt := weight a n
  nn i hi := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
     have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q3 q4
     have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 ha
     have q9 := fun (q7 : 0 < (mass n)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
       (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q7
     let q11 := Cash.Proof.pre (mass n) 1 Cash.Proof.eps
     have q12 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) q12
     have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
     have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q13 q14
     have q17 := fun (q10 : mass n ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 q10
     have q18 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (mass n)))
     have q20 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q21 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
     have q22 := @Cash.Proof.cLeaf ℝ q2 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := Cash.Proof.both _ _ _ _ _ _ _ q20 q22 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q23
     let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     have q26 := @Cash.Proof.ajs ℝ q2 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
     have q27 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) q25)
     have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) q24 (Cash.Proof.right1 _ _ _ _ _ q26 q27)
     have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (mass_ge n)
     have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q31 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
     have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q30 q31
     have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (@Cash.Rules.natNonneg ℝ q2 n)
     have q34 := Cash.Proof.hadd _ _ _ _ _ q29 q33 (@Cash.Proof.left1 ℝ _ _ _ _ q25 _ (@Cash.Proof.left0 ℝ _ _ q25 _ _ q25 (@Cash.Proof.cLeaf ℝ _ q21 _ _ rfl) (@Cash.Proof.azl ℝ _ q25)) (@Cash.Proof.aj ℝ _ _ q25))
     have q35 := Cash.Proof.right0 _ _ _ _ _ q20 (@Cash.Proof.azl ℝ q2 q25)
     have q36 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q34 q35
     have q37 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q39 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)) => have q38 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q36 q37 :); (Cash.Proof.hfalse q38 :)
     have q40 := Or.resolve_right (Or.imp q9 q17 (And.left q18)) q39
     have q41 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (mass n)⁻¹ 1 Cash.Proof.eps)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q41) rfl
     let q44 := a * (Nat.cast k + 1)
     let q45 := q44⁻¹
     have q47 := fun (q43 : 0 < q45) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q45 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q45) q30 (@Cash.Proof.azr ℝ _ _)) q43
     have q49 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps)
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
     let q51 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
     have q52 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q51)
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
     have q54 := Cash.Proof.mulR _ _ _ _ _ _ q50 q53 (@Cash.Proof.ajs ℝ _ _ _)
     have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q54
     have q56 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 q51) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q57 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q58 := Cash.Proof.both _ _ _ _ _ _ _ q56 q57 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q55 q58) (@Cash.Proof.azl ℝ _ _)
     have q61 := fun (q48 : q44 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 q48
     have q62 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q44))
     have q64 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q51)
     have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q30 q64
     have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 (@Cash.Rules.natNonneg ℝ q2 k)
     have q67 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q51)
     have q68 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q66 q67
     have q69 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q6 q68 q54
     have q71 := fun (q63 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 q51)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)))) =>
       have q70 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q63 q69 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q70 :)
     have q72 := Or.resolve_right (Or.imp q47 q61 (And.left q62)) q71
     let q73 := Cash.Proof.pre q45 1 Cash.Proof.eps
     have q74 := Cash.Proof.preL ((mass n)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q73)
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q74) (@Eq.refl Bool true)
     have q76 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q40 q42) q72 q75
     have q77 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ a _) (@Cash.Proof.normMul ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAtom ℝ _ _) q42)) (@Cash.Proof.normAtom ℝ q2 q45) q75
     have q78 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (a / mass n) q44) q77
     have q79 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 (Cash.Proof.pre (mass n)⁻¹ 1 q73)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q78 q79) (@Cash.Proof.azl ℝ _ _)
     have q83 := fun (q1 : ¬0 ≤ weight a n (slot a k)) => have q81 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q80 (Cash.Proof.negLE _ _ _ q1) :); have q82 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q76 q81 q79 :);
       (Cash.Proof.hfalse q82 :)
     exact Classical.byContradiction q83)
  total := by
    rw [Finset.sum_image (slot_strict ha).injective.injOn]
    simp_rw [weight_slot ha]
    rw [← Finset.sum_div]
    exact div_self (by change mass n ≠ 0; (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           let q3 := Cash.Proof.pre (mass n) 1 Cash.Proof.eps
                                           have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) q4
                                           have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                           have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                                           have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                           have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q11
                                           have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                             (Nat.cast n) 1 Cash.Proof.eps)))
                                           have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) q12 q13
                                           have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (mass_ge n)
                                           have q16 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q15 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q9 (@Cash.Proof.azl ℝ _ _))
                                             (@Cash.Proof.aj ℝ _ _ _))
                                           have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                           have q18 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                           have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q17 q18
                                           have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (@Cash.Rules.natNonneg ℝ q2 n)
                                           have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q22 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                           have q23 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q16 q20 (Cash.Proof.left0 _ _ _ _ _ q21 q22)
                                           have q24 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q26 := fun (q1 : ¬mass n ≠ 0) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q7 (Classical.byContradiction q1) :);
                                             have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q23 q24 :); (Cash.Proof.hfalse q25 :)
                                           exact Classical.byContradiction q26))

lemma gaps (ha : 0 < a) (n : ℕ) : Gaps a (beat ha n).times := by
  constructor
  · intro i h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
     have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q3 q4
     have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 ha
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))
     have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q7 q8
     have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (@Cash.Rules.natNonneg ℝ q2 k)
     have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))
     have q12 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q10 q11
     have q13 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
     have q15 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q15) rfl
     have q17 := Cash.Proof.mulR _ _ _ _ _ _ q14 q16 (@Cash.Proof.ajs ℝ _ _ _)
     have q18 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q6 q12 q17
     have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q17
     have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q19 q22) (@Cash.Proof.azl ℝ _ _)
     have q26 := fun (q1 : ¬0 < slot a k) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (Cash.Proof.negLT _ _ _ q1) :); have q25 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q18 q24 q22 :); (Cash.Proof.hfalse q25 :)
     exact Classical.byContradiction q26)
  · intro i hi j hj lt
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
    rcases Finset.mem_insert.mp hi with rfl | hi
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
       have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q3 q4
       have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 ha
       have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))
       have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q7 q8
       have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (@Cash.Rules.natNonneg ℝ q2 k)
       have q11 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
       have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q11) rfl
       have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
       have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normOne ℝ q2) q13
       have q15 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps)
       have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
       have q17 := Cash.Proof.mulR _ _ _ _ _ _ q16 q12 (@Cash.Proof.ajs ℝ _ _ _)
       have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q14 q17
       have q19 := Cash.Proof.normSub _ _ _ _ _ q18 q3 (@Cash.Proof.azr ℝ _ _)
       have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (Cash.Proof.normNeg (slot a k - 0) _ _ q19 q22) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q21 (@Cash.Proof.azr ℝ _ _))
       have q26 := fun (q1 : ¬a ≤ slot a k - 0) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :); have q25 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
         (Cash.Proof.hmul _ _ _ _ _ q6 q10 q12) q24 q20 :); (Cash.Proof.hfalse q25 :)
       exact Classical.byContradiction q26)

    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hi
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
     have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q3 q4
     have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 ha
     have q7 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q8 : ℝ := Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps
     have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.both _ _ _ _ _ _ _ q7 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q11 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast m) Cash.Proof.eps) _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q10
     have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8))
     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q11 q12
     have q14 := @StrictMono.lt_iff_lt _ _ _ _ _ (slot_strict ha) m k
     have q15 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) m k rfl (Iff.mp q14 lt)
     have q16 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 rfl
     have q18 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q8)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
     have q20 := Cash.Proof.mulR _ _ _ _ _ _ q17 q19 (@Cash.Proof.ajs ℝ _ _ _)
     have q21 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q21) rfl
     have q23 := Cash.Proof.mulR _ _ _ _ _ _ q20 q22 (@Cash.Proof.ajs ℝ _ _ _)
     have q24 := Cash.Proof.hmul _ _ _ _ _ q6 (Cash.Proof.certify _ _ _ _ q13 q15) q23
     have q25 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q26 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) (@Cash.Proof.normOne ℝ q2) q25
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
     have q29 := Cash.Proof.mulR _ _ _ _ _ _ q27 q28 (@Cash.Proof.ajs ℝ _ _ _)
     have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q26 q29
     have q31 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 q8) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _))
       (@Cash.Proof.mulR ℝ _ _ _ _ _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q16 rfl) q22 (@Cash.Proof.ajs ℝ _ _ _))) (Cash.Proof.normNeg _ _ _ q30 q33) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q32
       (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q35 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q36 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 q8) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q38 := Cash.Proof.normNeg (slot a k - a * (Nat.cast m + 1)) _ _ q34 q37
     have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q38 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q42 := fun (q1 : ¬a ≤ slot a k - slot a m) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (Cash.Proof.negLE _ _ _ q1) :); have q41 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q24 q40
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q35 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q36 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q41 :)
     exact Classical.byContradiction q42)

lemma fee (ha : 0 < a) (n : ℕ) :
    energyFee (beat ha n).times (beat ha n).wt = a / mass n := by
  refine Eq.trans ?_ ((congrArg (· * (a / mass n)) (beat ha n).total).trans (one_mul _))
  rw [energyFee,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [sq,mul_assoc]
  congr 1
  exact div_mul_cancel₀ _ ((gaps ha n).pos _ hi).ne'

lemma ready (B : ℝ) :
    ∀ᶠ n in atTop, ∀ a (ha : 0 < a), 1 ≤ a → (beat ha n).Ready a B := by
  have t := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.atTop_div_const (by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                     have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 10) q4
                                     have q6 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q5 q6
                                     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                     have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl) q9
                                     have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                     have q13 := fun (q1 : @Not (@LT.lt ℝ _ 0 10)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                       have q12 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q10 q11 :); (Cash.Proof.hfalse q12 :)
                                     exact Classical.byContradiction q13) : (0:ℝ)<10))
  obtain ⟨R,h⟩ := eventually_atTop.mp (t.eventually (ge_mem_nhds (by (set_option backward.isDefEq.respectTransparency false in
                                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 398)
                                                                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                      have q4 := Cash.Proof.mLeaf _ _ _ (⟨400, 0, 0⟩) (⟨1, 0, 399⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                      have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 400) q4
                                                                      have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 399⟩) (⟨1, 0, 399⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                      have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                                                                      have q8 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 399⟩) (⟨0, 1, 399⟩) rfl
                                                                      have q9 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 400) q7) q8
                                                                      have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 399⟩ Cash.Proof.eps)
                                                                      have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 q10
                                                                      have q13 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 399⟩) rfl) q6
                                                                      have q14 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 399⟩) (⟨1, 0, 399⟩) rfl
                                                                      have q16 := fun (q1 : @Not (@LT.lt ℝ _ 0 (1 / 400))) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (Cash.Proof.negLT _ _ _ q1) :);
                                                                        have q15 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q13 q14 :); (Cash.Proof.hfalse q15 :)
                                                                      exact Classical.byContradiction q16) : (0:ℝ)<1/400)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max R B))]
    with n big a ha one
  refine ⟨gaps ha n,?_⟩
  intro i hi
  obtain ⟨k,hk,e⟩ := Finset.mem_image.mp hi
  have nk := (Finset.mem_Ico.mp hk).1
  have ni : (n:ℝ) + 1 ≤ i := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                 have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                 let q4 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                 have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q3 (@Cash.Proof.azr ℝ q2 q4)
                                 have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (@Cash.Rules.natNonneg ℝ q2 n)
                                 have q7 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q4
                                 have q8 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q6 q7
                                 have q9 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge n k nk
                                 have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q10
                                 let q12 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                                 have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                 have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q11 q13
                                 have q15 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q8 (Cash.Proof.certify _ _ _ _ q14 q9) (@Cash.Proof.both ℝ _ _ q4 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) q10 (@Cash.Proof.azr ℝ _ _))
                                 have q16 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q16
                                 let q18 := Cash.Proof.pre a 1 Cash.Proof.eps
                                 have q19 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                 have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q17 q19
                                 have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 one
                                 have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q18) rfl
                                 have q23 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q18)
                                 have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                 have q25 := Cash.Proof.mulL _ _ _ _ _ _ q22 q24 (@Cash.Proof.ajs ℝ _ _ _)
                                 have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                 have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q12) rfl
                                 have q28 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                 let q29 := Cash.Proof.pre (Nat.cast k) 1 q18
                                 have q30 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.leaf ⟨1, 0, 0⟩ q18))
                                 have q31 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q26 q27 q28) q25 q30
                                 have q32 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q15 q21 q31
                                 have q33 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q33
                                 have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q4 _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ q4 _)) q34 (@Cash.Proof.aj ℝ _ _ _)
                                 have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q18) rfl
                                 have q38 := Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q18)
                                 have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                 have q40 := Cash.Proof.mulR _ _ _ _ _ _ q37 q39 (@Cash.Proof.ajs ℝ _ _ _)
                                 have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) q40
                                 have q42 := @Cash.Proof.cLeaf ℝ q2 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q43 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                 have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i) (Cash.Proof.normNeg _ _ _ q41 q44) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                 have q46 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q45 e
                                 have q47 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                                 have q49 := Cash.Proof.right0 _ _ _ _ _ q47 (@Cash.Proof.azl ℝ q2 q48)
                                 let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                                 have q51 := Cash.Proof.right1 _ _ _ _ _ q49 (@Cash.Proof.aj ℝ q2 q50 q48)
                                 have q52 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q4) (Cash.Proof.node q50 q48)
                                 have q56 := fun (q1 : ¬Nat.cast n + 1 ≤ i) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (Cash.Proof.negLE _ _ _ q1) :); have q53 := (Cash.Proof.hadd _ _ _ _ _ q36 q46
                                   (Cash.Proof.left1 _ _ _ _ _ q51 q52) :); have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q14 q9) q53 (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                   (@Cash.Proof.both ℝ _ _ _ _ q4 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                   have q55 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q32 q54 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                   (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) q44 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q55 :)
                                 exact Classical.byContradiction q56)
  change _ ≤ weight a n i ∧ B * weight a n i ≤ 1

  rw [weight,div_div,← mul_div_assoc]
  have mn := mass_ge n
  have p : 0 < mass n * i := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                 have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre i 1 Cash.Proof.eps)
                                 have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (mass n) _ _ _ 1 q3) rfl
                                 have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) (@Cash.Proof.normAtom ℝ q2 i) q4
                                 have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (mass n) 1 (Cash.Proof.pre i 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q5 q6) (@Cash.Proof.azl ℝ _ _)
                                 have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                 have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q11
                                 have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (mass n) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                   (Nat.cast n) 1 Cash.Proof.eps)))
                                 have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) q12 q13
                                 have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 mn
                                 have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                 have q17 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                 have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q16 q17
                                 have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (@Cash.Rules.natNonneg ℝ q2 n)
                                 have q20 := Cash.Proof.hadd _ _ _ _ _ q15 q19 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                 have q21 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (mass n) 1 Cash.Proof.eps))
                                 have q22 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q20 (Cash.Proof.right0 _ _ _ _ _ q9 q21)
                                 have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ i _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q12 (@Cash.Proof.ajs ℝ _ _ _)) ni
                                 have q24 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                 have q25 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                 have q26 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q9 q24) q25
                                 have q27 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q23 q26
                                 have q28 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q29 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                 have q30 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q27 q19 (Cash.Proof.left0 _ _ _ _ _ q28 q29)
                                 have q31 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q22 q30 q4
                                 have q32 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (mass n) 1 (Cash.Proof.pre i 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q34 := fun (q1 : ¬0 < mass n * i) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q31 q32 :);
                                   (Cash.Proof.hfalse q33 :)
                                 exact Classical.byContradiction q34)
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor
  · have sm : (i/10)^2 * exp (-(i/10)) ≤ 1/400 := h i (by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                           have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q3
                                                           let q5 := Cash.Proof.pre (max R B) 1 Cash.Proof.eps
                                                           have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                                           have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max R B)) q4 q6
                                                           have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (And.left (@Cash.Rules.max_rule ℝ q2 R B))
                                                           have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q9
                                                           have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                                           have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q10 q11
                                                           have q15 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (max R B)) q15
                                                           let q17 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                                                           let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                                           have q19 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q18
                                                           have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q16 q19
                                                           have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 big
                                                           have q22 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q23 := @Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                           have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q24
                                                           let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)
                                                           have q27 := @Cash.Proof.aj ℝ q2 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                                                           have q28 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17))
                                                           have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q25 (Cash.Proof.right1 _ _ _ _ _ q27 q28)
                                                           have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 ni
                                                           have q31 := Cash.Proof.right1 _ _ _ _ _ q23 (@Cash.Proof.azr ℝ q2 q26)
                                                           have q32 := Cash.Proof.left1 _ _ _ _ _ q31 (@Cash.Proof.aj ℝ q2 q18 q26)
                                                           have q33 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q18 q26)
                                                           have q34 := Cash.Proof.hadd _ _ _ _ _ q21 q30 (Cash.Proof.right1 _ _ _ _ _ q32 q33)
                                                           have q36 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q37 := Cash.Proof.both _ _ _ _ _ _ _ q36 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                           have q39 := fun (q1 : ¬R ≤ i) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.Proof.hadd _ _ _ _ _
                                                             (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q13 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                             have q35 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q14 q34 (@Cash.Proof.both ℝ _ _ _ _ _ _ q18 _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q22
                                                             (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right1 ℝ _ q18 q26 _ _ q18 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q18)) (@Cash.Proof.aj ℝ _ _ q18)) :);
                                                             have q38 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q35 q37 :); (Cash.Proof.hfalse q38 :)
                                                           exact Classical.byContradiction q39))
    rw [neg_div]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     let q4 := rexp (-(i / 10))
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q6 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (exp_pos (-(i / 10)))
     have q7 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (mass n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (mass n)) q7
     let q9 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
     let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     have q11 := @Cash.Proof.ajs ℝ q5 q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) (@Cash.Proof.normNat ℝ q5 2) q11
     have q13 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (mass n) 1 Cash.Proof.eps))
     let q14 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (mass n) 1 Cash.Proof.eps))
     have q15 := Cash.Proof.left0 _ _ _ _ _ q13 (@Cash.Proof.aj ℝ q5 q14 q10)
     have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q8 q15) (mass_le n)
     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) q17 (@Cash.Proof.azr ℝ q5 q10)
     have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (@Cash.Rules.natNonneg ℝ q5 n)
     have q20 := @Cash.Proof.aLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q21 := @Cash.Proof.aj ℝ q5 q14 (Cash.Proof.leaf ⟨2, 0, 0⟩ q9)
     have q22 := @Cash.Proof.left1 ℝ _ q14 q10 q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) (Cash.Proof.node q14 (Cash.Proof.leaf ⟨2, 0, 0⟩ q9)) q20 q21
     have q23 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q10 _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ q10 _)) q25
     let q27 := Cash.Proof.pre i 1 Cash.Proof.eps
     have q28 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
     have q29 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9))
     have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 i) q26 (Cash.Proof.right1 _ _ _ _ _ q28 q29)
     have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 ni
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q27) rfl
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
     have q35 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 2, 0⟩ q9)
     have q36 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 2, 0⟩ q9))
     have q37 := Cash.Proof.mulL _ _ _ _ _ _ q32 (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q35) q36
     have q38 := Cash.Proof.hmul _ _ _ _ _ q31 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q37
     have q39 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ q16 q19 q22) q38 (@Cash.Proof.both ℝ _ q14 _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q40 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ q10 _ (@Cash.Proof.hpos ℝ _ _ rfl) q19 (@Cash.Proof.aj ℝ _ _ q10)) q31 (@Cash.Proof.both ℝ _ _ q10 _ _ _ _ _ q23 (@Cash.Proof.right1 ℝ _ _ _ q10 _ _ q24
       (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
     have q41 := Cash.Proof.preL (mass n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q27)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
     have q43 := Cash.Proof.preB i _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q43 rfl
     have q45 := Cash.Proof.mulL _ _ _ _ _ _ q42 q44 (@Cash.Proof.ajs ℝ _ _ _)
     have q46 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q39 q40 q45
     have q47 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre i 2 Cash.Proof.eps)
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q47 rfl
     let q49 := Cash.Proof.pre (mass n) 1 q27
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q49) rfl
     have q51 := Cash.Proof.mulL _ _ _ _ _ _ q48 q50 (@Cash.Proof.aj ℝ _ _ _)
     have q52 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q46 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q51
     have q53 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre i 2 Cash.Proof.eps)
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q53) rfl
     have q55 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q49)
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q55 rfl
     let q57 := Cash.Proof.pre q4 1 (Cash.Proof.pre i 2 Cash.Proof.eps)
     let q58 := Cash.Proof.pre q4 1 q49
     have q59 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) (Cash.Proof.leaf ⟨0, 1, 1⟩ q58)
     have q60 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q6 q52 (Cash.Proof.mulR _ _ _ _ _ _ q54 q56 q59)
     have q61 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 398)
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨400, 0, 0⟩) (⟨1, 0, 399⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q63 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 400) q62
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 399⟩) (⟨1, 0, 399⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q63 q64
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q67 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 10) q66
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q5 q27) rfl
     have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 i) q67 q68
     have q70 := Cash.Proof.normPowOne _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 i 10) q69)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (⟨1, 0, 99⟩) q43 rfl
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (Cash.Proof.preR q4 _ _ _ 1 q47) rfl
     have q73 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q70 q71) (@Cash.Proof.normAtom ℝ q5 q4) q72
     have q74 := @Cash.Proof.cLeaf ℝ q5 q57 (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
     have q75 := @Cash.Proof.normNeg ℝ _ ((i / 10) ^ 2 * rexp (-(i / 10))) (Cash.Proof.leaf ⟨1, 0, 99⟩ q57) (Cash.Proof.leaf ⟨0, 1, 99⟩ q57) q73 q74
     have q76 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 400) q65) q75 (@Cash.Proof.aj ℝ _ _ _)
     have q77 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q76 sm
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 399⟩) (⟨100, 0, 0⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 99⟩) (⟨100, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q57) (@Eq.refl Bool true)
     have q80 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
     have q81 := Cash.Proof.hmul _ _ _ _ _ q77 (@Cash.Proof.hpos ℝ q5 (⟨100, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q78 q79 q80)
     have q82 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q4 1 Cash.Proof.eps)
     have q83 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q82 (@Eq.refl Bool true)
     have q84 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 q4) q83
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
     have q86 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (mass n)) (@Cash.Proof.normAtom ℝ q5 i) q85
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q55 rfl
     have q88 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q89 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q88
     have q90 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q84 q86 q87) q89 (@Cash.Proof.aj ℝ _ _ _)
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q58) (@Eq.refl Bool true)
     have q93 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre a 1 Cash.Proof.eps)
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q93 rfl
     have q95 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q58) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
     have q97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q23) (@Cash.Proof.ajs ℝ _ _ _)) one
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q93 rfl
     have q100 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
     have q101 := Cash.Proof.hmul _ _ _ _ _ q97 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q98 q99 q100)
     have q105 := fun (q1 : ¬2 * q4 * (mass n * i) ≤ a) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q90 (@Cash.Proof.negLE ℝ _ _ a q1) :); have q96 := (Cash.Proof.hmul _ _ _ _ _ q91 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q92 q94 q95) :); have q102 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q96 q101 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q103 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q81 q102 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
       (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q104 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q60 q103 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@Cash.Proof.cLeaf ℝ _ q57 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q58 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q104 :)
     exact Classical.byContradiction q105)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     let q4 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
     let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q3 (@Cash.Proof.azr ℝ q2 q5)
     have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℝ q2 n)
     have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q5 _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ q5 _)) q10
     let q12 := Cash.Proof.pre (mass n) 1 Cash.Proof.eps
     let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     have q14 := @Cash.Proof.aj ℝ q2 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
     let q15 := Cash.Proof.node q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
     have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q15
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) q11 (Cash.Proof.right1 _ _ _ _ _ q14 q16)
     have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 mn
     have q19 := Cash.Proof.hadd _ _ _ _ _ q7 q18 (@Cash.Proof.right1 ℝ _ _ q15 q5 q13 _ (@Cash.Proof.right1 ℝ _ q13 _ q5 _ q13 q9 (@Cash.Proof.azr ℝ _ q13)) (@Cash.Proof.aj ℝ _ _ q13))
     have q20 := Cash.Proof.right0 _ _ _ _ _ q8 (@Cash.Proof.azl ℝ q2 q13)
     have q21 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q19 q20
     have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     let q23 := Cash.Proof.pre a 1 Cash.Proof.eps
     have q24 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23)
     have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q22 q24
     have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 ha
     let q27 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
     have q28 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
     have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q3 q28
     have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 (@Cash.Rules.natNonneg ℝ q2 k)
     have q31 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q27)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
     have q33 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q34 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normOne ℝ q2) q33
     have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q23) rfl
     have q36 := Cash.Proof.mulR _ _ _ _ _ _ q35 q32 (@Cash.Proof.ajs ℝ _ _ _)
     have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q34 q36
     have q38 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 q27) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := @Cash.Proof.cLeaf ℝ q2 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i) (Cash.Proof.normNeg _ _ _ q37 q40) (@Cash.Proof.aj ℝ _ _ _)
     have q42 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q41 e
     have q43 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q26 q30 q32) q42 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q38 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q44 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre i 1 Cash.Proof.eps)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (mass n) _ _ _ 1 q44) rfl
     have q46 := Cash.Proof.preL (mass n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q23)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q46 rfl
     have q48 := Cash.Proof.mulR _ _ _ _ _ _ q45 q47 (@Cash.Proof.ajs ℝ _ _ _)
     have q49 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q21 q43 q48
     let q50 := Cash.Proof.pre (max R B) 1 Cash.Proof.eps
     have q51 := @Cash.Proof.cLeaf ℝ q2 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (max R B)) q51
     let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
     have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q52 (@Cash.Proof.ajs ℝ q2 q5 q53)
     have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 big
     have q56 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q55 (@Cash.Proof.aj ℝ _ _ _)
     have q57 := And.left (And.right (@Cash.Rules.max_rule ℝ q2 R B))
     let q58 := Cash.Proof.pre B 1 Cash.Proof.eps
     have q59 := @Cash.Proof.cLeaf ℝ q2 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 B) q59
     have q61 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 1, 0⟩ q58)
     have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max R B)) q60 q61
     have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 q57
     have q64 := Cash.Proof.right1 _ _ _ _ _ q9 (@Cash.Proof.azr ℝ q2 q13)
     have q65 := Cash.Proof.left1 _ _ _ _ _ q64 (@Cash.Proof.aj ℝ q2 q53 q13)
     have q66 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q53 q13)
     have q67 := Cash.Proof.hadd _ _ _ _ _ q55 q18 (Cash.Proof.right1 _ _ _ _ _ q65 q66)
     have q68 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q63 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _))) q67 (@Cash.Proof.both ℝ _ _ _ _ _ _ q13 _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q8 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right0 ℝ _ q53 q13 _ _ q13 q51 (@Cash.Proof.azl ℝ q2 q13)) (@Cash.Proof.aj ℝ _ _ q13))
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q58) rfl
     have q70 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q23)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q70 rfl
     have q72 := Cash.Proof.mulR _ _ _ _ _ _ q69 q71 (@Cash.Proof.aj ℝ _ _ _)
     have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q12) rfl
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
     have q75 := Cash.Proof.mulR _ _ _ _ _ _ q73 q74 (@Cash.Proof.ajs ℝ _ _ _)
     let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (mass n) 1 q23)
     have q77 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) q76
     let q78 := Cash.Proof.pre B 1 q23
     let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ q78
     let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
     have q81 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) q76) (Cash.Proof.node q79 q80)
     have q82 := Cash.Proof.both _ _ _ _ _ _ _ q77 (@Cash.Proof.aj ℝ q2 q79 q80) q81
     have q83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q8) (@Cash.Proof.ajs ℝ _ _ _)) one
     have q84 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q68 q83 (Cash.Proof.mulL _ _ _ _ _ _ q72 q75 q82)
     have q85 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q63 q84 (@Cash.Proof.both ℝ _ _ _ _ _ q76 _ _ (@Cash.Proof.right0 ℝ _ _ q76 _ _ q76 (@Cash.Proof.cLeaf ℝ _ q58 _ _ rfl) (@Cash.Proof.azl ℝ _ q76))
       (@Cash.Proof.right0 ℝ _ q79 q80 _ _ _ (@Cash.Proof.ajs ℝ _ _ q79) (@Cash.Proof.aj ℝ _ _ q80)) (@Cash.Proof.aj ℝ _ q76 _))
     have q86 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q76
     have q87 := @Cash.Proof.cLeaf ℝ q2 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q88 := @Cash.Proof.right1 ℝ _ q79 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) q53 Cash.Proof.z q79 q87 (@Cash.Proof.azr ℝ q2 q79)
     let q89 := Cash.Proof.node q80 q5
     have q90 := Cash.Proof.both _ _ _ _ _ _ _ q88 (@Cash.Proof.ajs ℝ q2 q5 q80) (@Cash.Proof.aj ℝ q2 q79 q89)
     let q91 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q76
     let q92 := Cash.Proof.node q79 q89
     have q93 := Cash.Proof.both _ _ _ _ _ _ _ q86 q90 (@Cash.Proof.aj ℝ q2 q91 q92)
     have q94 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q56 q85 q93
     have q95 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (mass n) 1 (Cash.Proof.pre i 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normMul ℝ _ _ i q13 _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) (@Cash.Proof.normAtom ℝ q2 i) q45)
       (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q95
     have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
     have q98 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 B) (@Cash.Proof.normAtom ℝ q2 a) q97
     let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (mass n) 1 (Cash.Proof.pre i 1 Cash.Proof.eps))
     have q100 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) q99
     have q103 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q76 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z q76 q8 (@Cash.Proof.azl ℝ q2 q76)
     have q104 := @Cash.Proof.cLeaf ℝ q2 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q105 := @Cash.Proof.cLeaf ℝ q2 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q106 := Cash.Proof.both _ _ _ _ _ _ _ q105 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q107 := Cash.Proof.both _ _ _ _ _ _ _ q104 q106 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q108 := Cash.Proof.right1 _ _ _ _ _ q107 (@Cash.Proof.azr ℝ q2 q99)
     have q109 := @Cash.Proof.both ℝ _ q91 q92 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q99 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) q15)) q76 q99 (Cash.Proof.node q76 q99) q103 q108 (@Cash.Proof.aj ℝ q2 q76 q99)
     have q112 := fun (q1 : ¬B * a ≤ 1 * (mass n * i)) => have q101 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q98 q96 q100) (Cash.Proof.negLE _ _ _ q1) :); have q102 := (Cash.Proof.hadd _ _ _ _ _ q18 q101
       (@Cash.Proof.left1 ℝ _ _ q15 _ _ _ (@Cash.Proof.right1 ℝ _ q99 _ q15 _ _ (@Cash.Proof.ajs ℝ _ q15 _) (@Cash.Proof.aj ℝ _ q99 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q110 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q94 q102 q109 :); have q111 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q49 q110 (@Cash.Proof.both ℝ _ _ _ q76 q99 _ _ _
       (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q95 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q111 :)
     exact Classical.byContradiction q112)

set_option maxHeartbeats 4000000 in
private lemma oscillation (f : ℕ → ℂ) (h : ∀ k, ‖f k‖ = 1) (n m : ℕ) (le : n ≤ m) :
    ‖∑ k ∈ Finset.Ico n m, note k * (f k - f (k+1))‖ ≤ 2 * note n := by
  (set_option backward.isDefEq.respectTransparency false in
   have q1 := @rfl ℂ (∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1)))
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @congrArg _ Prop _ _ (fun _a => ‖_a‖ ≤ 2 * note n) q1
   have q6 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m)
   have q7 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|)
   have q8 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q7 q8
   have q10 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q11 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q6 q9 q10
   have q13 := fun (q5 : |note m| = note m) => @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ q11 q5
   have q15 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q6 q15
   have q17 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q18 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q16 q9 q17
   have q20 := fun (q14 : |note m| = -note m) => @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ q18 q14
   have q21 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m)
   have q22 := Or.imp q13 q20 (And.right (And.right (And.right q21)))
   have q24 := @Cash.Proof.normNat ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) 2
   have q25 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n)
   have q26 := @Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have q27 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q26 rfl
   have q28 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q24 q25 q27
   have q29 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q30 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q28 q16 q29
   have q31 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note m) * f m‖)
   have q32 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal
     (note k) * (f k - f (k + 1)) + Complex.ofReal (note m) * f m‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q31 q32
   have q34 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f
     (k + 1)) + Complex.ofReal (note m) * f m‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q35 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q30 q33 q34
   have q36 := @Finset.Ico_self ℕ n Nat.instPreorder Nat.instLocallyFiniteOrder
   have q37 := @congrArg _ Prop _ _ (fun _a => ‖∑ k ∈ _a, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note n) * f n‖ ≤ 2 * note n - note n) q36
   have q38 := @Finset.sum_empty ℕ ℂ (fun k => Complex.ofReal (note k) * (f k - f (k + 1))) Complex.instAddCommMonoid
   have q39 := @congrArg _ Prop _ _ (fun _a => ‖_a + Complex.ofReal (note n) * f n‖ ≤ 2 * note n - note n) q38
   have q40 := @zero_add ℂ Complex.addGroupWithOne.toAddZeroClass (Complex.ofReal (note n) * f n)
   have q41 := @congrArg _ Prop _ _ (fun _a => ‖_a‖ ≤ 2 * note n - note n) q40
   have q42 := @NormedDivisionRing.toNormMulClass ℂ NormedField.toNormedDivisionRing
   have q43 := @norm_mul _ _ _ q42 (Complex.ofReal (note n)) (f n)
   have q44 := @congrArg _ Prop _ _ (fun _a => _a ≤ 2 * note n - note n) q43
   have q45 := @congrArg _ Prop _ _ (fun _a => ‖Complex.ofReal (note n)‖ * _a ≤ 2 * note n - note n) (h n)
   have q46 := @congrArg _ Prop _ _ (fun _a => _a * 1 ≤ 2 * note n - note n) (Complex.norm_real (note n))
   have q49 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹)
   have q50 := @Cash.Proof.normZero ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
   have q51 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.z ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))
   have q52 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q50 q51
   have q53 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q54 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q49 q52 q53
   have q56 := fun (q48 : @LE.le ℝ _ 0 ((Nat.cast n + 1)⁻¹)) => @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q54 q48
   have q58 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q59 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast n) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q58 q59 q51
   have q61 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast n)
   have q62 := @Cash.Proof.normOne ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
   have q63 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast n) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have q64 := @Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q61 q62 q63
   have q65 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q64 q60
   have q66 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast n) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have q67 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q50 q65 q66
   have q69 := fun (q57 : @LT.lt ℝ _ (Nat.cast n + 1) 0) => @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q67 q57
   have q70 := @Cash.Rules.inv_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast n + 1)
   have q73 := @Cash.Rules.div_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) 1 (Nat.cast n + 1)
   have q74 := @Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have q75 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 (@Eq.refl Bool true)
   have q76 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q62 q49 q75
   have q77 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|1 / (Nat.cast n + 1)|)
   have q78 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|1 / (Nat.cast n + 1)|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q77 q78
   have q80 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|1 / (Nat.cast n + 1)|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q81 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ (Eq.trans q73 q76) q79 q80
   have q83 := fun (q72 : @Eq ℝ (|1 / (Nat.cast n + 1)|) (1 / (Nat.cast n + 1))) => @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ q81 q72
   have q85 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (Eq.trans q73 q76) q85
   have q87 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|1 / (Nat.cast n + 1)|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q88 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q86 q79 q87
   have q90 := fun (q84 : @Eq ℝ (|1 / (Nat.cast n + 1)|) (-(1 / (Nat.cast n + 1)))) => @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ q88 q84
   have q91 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (1 / (Nat.cast n + 1))
   have q92 := Or.imp q83 q90 (And.right (And.right (And.right q91)))
   have q94 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q74 rfl
   have q95 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q24 (Eq.trans q73 q76) q94
   have q96 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q97 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q95 q86 q96
   have q98 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (2 * note n - 1 / (Nat.cast n + 1)) _ _ q97 q85
   have q99 := Eq.trans (Cash.Rules.realNorm (1 / (Nat.cast n + 1))) q77
   have q100 := @Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|1 / (Nat.cast n + 1)|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have q101 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 (@Eq.refl Bool true)
   have q102 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q99 q62 q101
   have q103 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|1 / (Nat.cast n + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q104 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖note n‖ * 1) _ _ _ _ q102 q98 q103
   have q106 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|1 / (Nat.cast n + 1)|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q107 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q106 q85 q51
   have q111 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) rfl
   have q112 := @Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have q113 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q112 (@Eq.refl Bool true)
   have q115 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|1 / (Nat.cast n + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q116 := @Cash.Proof.right1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q96 q115
   have q118 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q119 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q106 q118 q51
   have q124 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast n) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q125 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q61 q52 q124
   have q126 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) n
   have q127 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q125 q126
   have q128 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) rfl
   have q129 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast n) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q130 := @Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q58 q129
   have q134 := fun (q123 : @Cash.Proof.Holds ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast n) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) => have q131 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q128 q123 q130 :);
     have q132 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ q127 q131 q59 :);
     (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q132 :)
   have q136 := fun (q47 : ¬‖note n‖ * 1 ≤ 2 * note n - note n) => have q105 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q104 (@Cash.Proof.negLE ℝ _ _ _ q47) :);
     have q110 := (fun (q93 : @Cash.Proof.Holds ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|1 / (Nat.cast n + 1)|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) => have q108 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q93 q105 q107 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q108 :) :); have q122 := (fun
     (q71 : @Cash.Proof.Holds ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast n + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) => have q114 := (@Cash.Proof.hmul _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q71 q111 q113 :); have q117 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ _ q114 q105 q116 :); have q120 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left q92 q110) q117 q119 :); (@Cash.Proof.hfalse _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q120 :) :); (Or.elim (Or.imp q56 q69 (And.left q70)) q122 q134 :)
   have q137 := Eq.mpr (id q45) (Eq.mpr (id q46) (Classical.byContradiction q136))
   have q138 := Eq.mpr (id q39) (Eq.mpr (id q41) (Eq.mpr (id q44) q137))
   have q197 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q216 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q269 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q275 := @Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))
   have q276 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q275 rfl
   have q328 := @Cash.Proof.normNat ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) 1
   have q330 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q334 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q361 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) rfl
   have q367 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q275 rfl
   have q371 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q386 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have q431 := fun (q139 : ℕ) (q140 : n ≤ q139) (q141 : ‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note q139) * f q139‖ ≤ 2 * note n - note q139) =>
     have q142 := (@Finset.sum_Ico_succ_top ℂ Complex.instAddCommMonoid _ _ q140 (fun k => Complex.ofReal (note k) * (f k - f (k + 1))) :); have q143 := (@congrArg _ Prop _ _ (fun _a => ‖_a + Complex.ofReal (note (q139 + 1)) * f
     (q139 + 1)‖ ≤ 2 * note n - note (q139 + 1)) q142 :); have q144 := (@mul_sub ℂ Complex.instNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (Complex.ofReal (note q139)) (f q139) (f (q139 + 1)) :);
     have q145 := (@congrArg _ Prop _ _ (fun _a => ‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1)) + _a + Complex.ofReal (note (q139 + 1)) * f (q139 + 1)‖ ≤ 2 * note n - note (q139 + 1)) q144 :);
     have q146 := (@add_sub_assoc ℂ Complex.addGroupWithOne.toAddGroup.toSubNegMonoid (∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1))) (Complex.ofReal (note q139) * f q139) (Complex.ofReal (note q139) * f
     (q139 + 1)) :); have q147 := (@congrArg _ Prop _ _ (fun _a => ‖_a + Complex.ofReal (note (q139 + 1)) * f (q139 + 1)‖ ≤ 2 * note n - note (q139 + 1)) (Eq.symm q146) :); have q148 := (@sub_add ℂ AddCommGroup.toDivisionAddCommMonoid
     (∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note q139) * f q139) (Complex.ofReal (note q139) * f (q139 + 1)) (Complex.ofReal (note (q139 + 1)) * f (q139 + 1)) :);
     have q149 := (@congrArg _ Prop _ _ (fun _a => ‖_a‖ ≤ 2 * note n - note (q139 + 1)) q148 :); have q150 := (@sub_mul ℂ Complex.instNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (Complex.ofReal (note q139))
     (Complex.ofReal (note (q139 + 1))) (f (q139 + 1)) :); have q151 := (@congrArg _ Prop _ _ (fun _a => ‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note q139) * f q139 - _a‖ ≤ 2 * note n - note
     (q139 + 1)) (Eq.symm q150) :); have q152 := (Eq.symm (Complex.ofReal_sub (note q139) (note (q139 + 1))) :); have q153 := (@congrArg _ Prop _ _ (fun _a => ‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f
     (k + 1)) + Complex.ofReal (note q139) * f q139 - _a * f (q139 + 1)‖ ≤ 2 * note n - note (q139 + 1)) q152 :); have q154 := (@norm_mul _ _ _ q42 (Complex.ofReal (note q139 - note (q139 + 1))) (f (q139 + 1)) :);
     have q155 := (@congrArg _ Prop _ _ (fun _a => ‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note q139) * f q139‖ + _a ≤ 2 * note n - note (q139 + 1)) q154 :); have q156 := (@congrArg _ Prop _ _
     (fun _a => ‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note q139) * f q139‖ + ‖Complex.ofReal (note q139 - note (q139 + 1))‖ * _a ≤ 2 * note n - note (q139 + 1)) (h (q139 + 1)) :);
     have q157 := (@congrArg _ Prop _ _ (fun _a => ‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note q139) * f q139‖ + _a * 1 ≤ 2 * note n - note (q139 + 1)) (Complex.norm_real (note q139 - note
     (q139 + 1))) :); have q160 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) :); have q161 := (@Cash.Proof.normAtom ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) :); have q162 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :);
     have q163 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q161 q162 :); have q164 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q165 := (@Cash.Proof.normSub _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q160 q163 q164 :); have q166 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note
     (q139 + 1)|) :); have q167 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note
     (q139 + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q168 := (@Cash.Proof.normNeg _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q166 q167 :); have q169 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q170 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q171 := (@Cash.Proof.left1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q169 q170 :);
     have q172 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q165 q168 q171 :); have q174 := (fun (q159 : |note q139 - note (q139 + 1)| = note q139 - note (q139 + 1)) =>
     @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ q172 q159 :); have q176 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :);
     have q177 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q178 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q176 q177 q51 :); have q179 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q165 q178 :);
     have q180 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q181 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q182 := (@Cash.Proof.left1 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q180 q181 :); have q183 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q179 q168 q182 :);
     have q185 := (fun (q175 : |note q139 - note (q139 + 1)| = -(note q139 - note (q139 + 1))) => @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ q183 q175 :);
     have q186 := (@Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139 - note (q139 + 1)) :); have q187 := (Or.imp q174 q185 (And.right (And.right (And.right q186))) :);
     have q189 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note q139) * f q139‖) :);
     have q190 := (@Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1
     (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have q191 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨1, 0, 0⟩) q190 (@Eq.refl Bool true) :); have q192 := (@Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ (Eq.trans (@Cash.Rules.realNorm _) q166) q62 q191 :);
     have q193 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note q139) * f q139‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q194 := (@Cash.Proof.normAdd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q189 q192 q193 :); have q195 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q196 := (@Cash.Proof.normSub _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q28 q163 q195 :); have q198 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q176 q197 q51 :);
     have q199 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q196 q198 :); have q200 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n q139, Complex.ofReal
     (note k) * (f k - f (k + 1)) + Complex.ofReal (note q139) * f q139‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q201 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 2, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q202 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f
     (k + 1)) + Complex.ofReal (note q139) * f q139‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 2, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q203 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q200 q201 q202 :);
     have q204 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q194 q199 q203 :); have q206 := (@Cash.Proof.normNeg _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q160 q177 :); have q207 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q208 := (@Cash.Proof.normSub _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q28 q206 q207 :); have q209 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note q139) * f q139‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q210 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q189 q209 :);
     have q211 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f
     (k + 1)) + Complex.ofReal (note q139) * f q139‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q212 := (@Cash.Proof.normSub _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q208 q210 q211 :); have q213 := (@Cash.Proof.certify _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q212 q141 :); have q214 := (@Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q215 := (@Cash.Proof.left0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q209 q214 :); have q217 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q218 := (@Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q219 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q216 q217 q218 :);
     have q220 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q221 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q215 q219 q220 :);
     have q223 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1
     (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q224 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q223 q177 q51 :); have q225 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q176 q224 q51 :);
     have q231 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q232 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q58 q231 q51 :);
     have q233 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) :); have q234 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have q235 := (@Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q233 q62 q234 :);
     have q236 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q235 q232 :); have q237 := (@Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q238 := (@Cash.Proof.normSub _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q50 q236 q237 :); have q240 := (fun (q230 : @Eq ℝ (Nat.cast q139 + 1) 0) => @Cash.Proof.certify _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ q238 q230 :); have q242 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     ((Nat.cast q139 + 1)⁻¹) :); have q243 := (@Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have q244 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _
     (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q243 (@Eq.refl Bool true) :); have q245 := (@Cash.Proof.preL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) _ _ _ 1 q243 :); have q246 := (@Cash.Proof.mLeaf _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q245 (@Eq.refl Bool true) :); have q247 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q248 := (@Cash.Proof.mulL _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ q244 q246 q247 :); have q249 := (@Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q235 q242 q248 :);
     have q250 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q251 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q252 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q250 q251 q51 :); have q253 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q249 q252 :);
     have q254 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q255 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q256 := (@Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q254 q255 :);
     have q257 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q62 q253 q256 :); have q259 := (fun (q241 : @Eq ℝ ((Nat.cast q139 + 1) * (Nat.cast q139 + 1)⁻¹) 1) =>
     @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ q257 q241 :); have q260 := (@Cash.Rules.inv_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (Nat.cast q139 + 1) :); have q261 := (And.right (And.right (And.right (And.right q260))) :); have q263 := (@Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q264 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q233 q52 q263 :);
     have q265 := (@Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q139 :); have q266 := (@Cash.Proof.certify _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q264 q265 :); have q267 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q268 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q128 q266 q267 :);
     have q270 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q271 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q269 q270 q51 :); have q274 := (fun (q262 : @Cash.Proof.Holds ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq
     (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) => have q272 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ q262 q268 q271 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q272 :) :);
     have q277 := (@Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have q278 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q277
     (@Eq.refl Bool true) :); have q279 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩)
     (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q280 := (@Cash.Proof.mulL _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ q276 q278 q279 :); have q281 := (@Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q282 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q281
     (@Eq.refl Bool true) :); have q283 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q284 := (@Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ q280 q282 q283 :);
     have q285 := (@Cash.Proof.heqMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (Or.resolve_left (Or.imp q240 q259 q261) q274) q284 :); have q287 := (@Cash.Proof.azr ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q288 := (@Cash.Proof.normSub _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q242 q52 q287 :); have q290 := (fun (q286 : @LT.lt ℝ _ 0 ((Nat.cast q139 + 1)⁻¹)) => @Cash.Proof.certify _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q288 q286 :); have q293 := (fun (q291 : @LE.le ℝ _ (Nat.cast q139 + 1) 0) => @Cash.Proof.certify _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q238 q291 :); have q294 := (Or.imp q290 q293 (And.left (And.right (And.right q260))) :); have q298 := (fun (q295 : @Cash.Proof.Holds ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) => have q296 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ q295 q268 q271 :);
     (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q296 :) :); have q299 := (@Cash.Rules.div_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) 1 (Nat.cast
     (q139 + 1) + 1) :); have q300 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) :); have q301 := (@Cash.Proof.epsL ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have q302 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q301
     (@Eq.refl Bool true) :); have q303 := (@Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q62 q300 q302 :); have q304 := (@Cash.Rules.div_rule ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) 1 (Nat.cast q139 + 1) :); have q305 := (@Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q62 q242 q244 :);
     have q306 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (Eq.trans q304 q305) q250 :); have q307 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q308 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ (Eq.trans q299 q303) q306 q307 :);
     have q310 := (@Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q311 := (@Cash.Proof.right1 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q250 q310 :); have q313 := (@Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have q314 := (@Cash.Proof.preR _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) _ _ _ 1 q313 :); have q315 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨1, 0, 0⟩) q314 (@Eq.refl Bool true) :); have q316 := (@Cash.Proof.preR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) _ _ _ 1 q277 :); have q317 := (@Cash.Proof.mLeaf _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q316 (@Eq.refl Bool true) :); have q318 := (@Cash.Proof.ajs ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q319 := (@Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ q315 q317 q318 :);
     have q320 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q313 rfl :); have q321 := (@Cash.Proof.mLeaf _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q277 rfl :); have q322 := (@Cash.Proof.mulL _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ q320 q321 q307 :); have q323 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) :); have q324 := (@Cash.Proof.mulR _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ q322 q319 q323 :); have q327 := (@Cash.Rules.castNatAdd ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q139 1 :);
     have q329 := (@Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q233 q328 q234 :); have q331 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q332 := (@Cash.Proof.left0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q330 q331 :);
     have q333 := (@Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ (Eq.trans q327 q329) q62 q332 :); have q335 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q334 q231 q51 :); have q336 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q333 q335 :);
     have q337 := (@Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 2, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q338 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q50 q336 q337 :); have q340 := (fun
     (q326 : @Eq ℝ (Nat.cast (q139 + 1) + 1) 0) => @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ q338 q326 :); have q342 := (@Cash.Proof.mLeaf _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q301 rfl :); have q343 := (@Cash.Proof.preL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (Nat.cast q139) _ _ _ 1 q301 :); have q344 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q343 (@Eq.refl Bool true) :);
     have q345 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q346 := (@Cash.Proof.mulL _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ q342 q344 q345 :); have q347 := (@Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q333 q300 q346 :);
     have q348 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1
     (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl :); have q349 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1
     (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q350 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q348 q349 q51 :); have q351 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q347 q350 :);
     have q352 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 2, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q353 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 2, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q354 := (@Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q352 q353 :);
     have q355 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q62 q351 q354 :); have q357 := (fun (q341 : @Eq ℝ ((Nat.cast (q139 + 1) + 1) * (Nat.cast (q139 + 1) + 1)⁻¹) 1) =>
     @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ q355 q341 :); have q358 := (@Cash.Rules.inv_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (Nat.cast (q139 + 1) + 1) :); have q359 := (And.right (And.right (And.right (And.right q358))) :); have q362 := (@Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have q363 := (@Cash.Proof.mLeaf _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q362 rfl :); have q364 := (@Cash.Proof.hmul _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q266 q361 q363 :); have q365 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q366 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.ge _ _ _ q128 q364 q365 :);
     have q368 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q362 rfl :); have q369 := (@Cash.Proof.mulL _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ q367 q368 q331 :); have q370 := (@Cash.Proof.hmul _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ _ q366 q111 q369 :); have q372 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q371 q270 q51 :); have q375 := (fun (q360 : @Cash.Proof.Holds ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq
     (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 2, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) => have q373 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ q360 q370 q372 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q373 :) :);
     have q376 := (@Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1
     (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl :); have q377 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q378 := (@Cash.Proof.right1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q376 q377 :); have q379 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q380 := (@Cash.Proof.left0 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q378 q379 :); have q381 := (@Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q382 := (@Cash.Proof.left1 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q349 q381 :); have q383 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q139) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast q139 + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q384 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q380 q382 q383 :); have q387 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast (q139 + 1) + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :);
     have q388 := (@Cash.Proof.right1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q387 q386 :); have q389 := (@Cash.Proof.right0 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q388 q254 :); have q390 := (@Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q389 q255 :);
     have q392 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q269 q250 q51 :); have q393 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q392 q251 q51 :); have q396 := (fun (q229 : ¬note (q139 + 1) ≤ note q139) => have q309 := (@Cash.Proof.certify _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q308 (Cash.Proof.negLE _ _ _ q229) :); have q312 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ (Or.resolve_right q294 q298) q309 q311 :); have q325 := (@Cash.Proof.hmul _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ q309 q268 q324 :); have q385 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ _ q325 (Or.resolve_left (Or.imp q340 q357 q359) q375) q384 :); have q391 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q312 q385 q390 :); have q394 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ q285 q391 q393 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q394 :) :);
     have q397 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q165 (Classical.byContradiction q396) :); have q398 := (@Cash.Proof.epsR ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have q399 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q398 rfl :);
     have q400 := (@Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have q401 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q400 rfl :);
     have q402 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 2, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q403 := (@Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ q399 q401 q402 :);
     have q404 := (@Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q397 q111 q403 :); have q405 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 2, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note q139) * f q139‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q406 := (@Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :);
     have q407 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q408 := (@Cash.Proof.right1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q406 q407 :); have q409 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f
     (k + 1)) + Complex.ofReal (note q139) * f q139‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (⟨0, 2, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q410 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q405 q408 q409 :);
     have q411 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ _ q404 q213 q410 :); have q412 := (@Cash.Proof.aLeaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl :); have q413 := (@Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q414 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q209 q412 q413 :);
     have q415 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have q416 := (@Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q417 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q216 q415 q416 :);
     have q418 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have q419 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q414 q417 q418 :);
     have q421 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q422 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q223 q421 q51 :); have q423 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q162 q422 q51 :);
     have q426 := (fun (q158 : ¬‖∑ k ∈ Finset.Ico n q139, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note q139) * f q139‖ + ‖note q139 - note (q139 + 1)‖ * 1 ≤ 2 * note n - note (q139 + 1)) =>
     have q205 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q204 (@Cash.Proof.negLE ℝ _ _ _ q158) :); have q222 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q205 q213 q221 :); have q228 := (fun (q188 : @Cash.Proof.Holds ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq
     (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note (q139 + 1)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note q139 - note (q139 + 1)|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note q139) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))))) => have q226 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ q188 q222 q225 :);
     (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q226 :) :); have q420 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.ge _ _ _ q205 q411 q419 :); have q424 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left q187 q228) q420 q423 :); (@Cash.Proof.hfalse _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q424 :) :); have q427 := (Eq.mpr (id q157) (Classical.byContradiction q426) :); have q428 := (LE.le.trans (@norm_sub_le _ _ _ _) (Eq.mpr (id q155) (Eq.mpr
     (id q156) q427)) :); have q429 := (Eq.mpr (id q149) (Eq.mpr (id q151) (Eq.mpr (id q153) q428)) :); (Eq.mpr (id q143) (Eq.mpr (id q145) (Eq.mpr (id q147) q429)) :)
   have q432 := @Nat.le_induction n (fun j nj => ‖∑ k ∈ Finset.Ico n j, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note j) * f j‖ ≤ 2 * note n - note j) (Eq.mpr (id q37) q138) q431 m le
   have q433 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q35 q432
   have q434 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q28 q197
   have q435 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1))‖)
   have q436 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1))‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 2, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note n) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q437 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q435 q434 q436
   have q439 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q440 := @Cash.Proof.left0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q197 q439
   have q441 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note m) * f m‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1))‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q442 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f
     (k + 1)) + Complex.ofReal (note m) * f m‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1))‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q443 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q441 q440 q442
   have q445 := @Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have q446 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q445 rfl
   have q447 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.realNorm _) q7) q62 q446
   have q448 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note m) * f m‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q449 := @Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q31 q447 q448
   have q450 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal
     (note k) * (f k - f (k + 1))‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q451 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q435 q450
   have q452 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note m) * f m‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1))‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q453 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f
     (k + 1)) + Complex.ofReal (note m) * f m‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1))‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q454 := @Cash.Proof.left0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q452 q453
   have q455 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q449 q451 q454
   have q456 := @congrArg _ Prop _ _ (fun _a => ‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1))‖ ≤ ‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note m) * f m‖ + ‖Complex.ofReal
     (note m)‖ * _a) (h m)
   have q457 := @add_sub_cancel_right ℂ Complex.addGroupWithOne.toAddGroup (∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1))) (Complex.ofReal (note m) * f m)
   have q458 := @congrArg _ Prop _ _ (fun _a => ‖_a‖ ≤ ‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note m) * f m‖ + ‖Complex.ofReal (note m) * f m‖) q457
   have q459 := @norm_sub_le ℂ SeminormedAddCommGroup.toSeminormedAddGroup (∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note m) * f m) (Complex.ofReal (note m) * f m)
   have q460 := @norm_mul _ _ _ q42 (Complex.ofReal (note m)) (f m)
   have q461 := @congrArg _ Prop _ _ (fun _a => ‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1))‖ ≤ ‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note m) * f m‖ + _a) q460
   have q462 := @congrArg _ Prop _ _ (fun _a => ‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1))‖ ≤ ‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1)) + Complex.ofReal (note m) * f m‖ + _a * 1)
     (Complex.norm_real (note m))
   have q463 := Eq.mp q462 (Eq.mp q456 (Eq.mp q461 (Eq.mp q458 q459)))
   have q464 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q455 q463
   have q465 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal
     (note k) * (f k - f (k + 1)) + Complex.ofReal (note m) * f m‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q466 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q465 q450 q51
   have q467 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q468 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have q469 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q466 q467 q468
   have q471 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q472 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q15 q471 q51
   have q476 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q50 q51
   have q477 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q478 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q6 q476 q477
   have q480 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m)
   have q481 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q482 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q480 q52 q481
   have q483 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) m
   have q484 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q482 q483
   have q486 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast m + 1)⁻¹)
   have q487 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast m + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q488 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q486 q52 q487
   have q490 := fun (q485 : @LT.lt ℝ _ 0 ((Nat.cast m + 1)⁻¹)) => @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q488 q485
   have q492 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q493 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q58 q492 q51
   have q494 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have q495 := @Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q480 q62 q494
   have q496 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q495 q493
   have q497 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have q498 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q50 q496 q497
   have q500 := fun (q491 : @LE.le ℝ _ (Nat.cast m + 1) 0) => @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q498 q491
   have q501 := @Cash.Rules.inv_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m + 1)
   have q502 := Or.imp q490 q500 (And.left (And.right (And.right q501)))
   have q504 := @Cash.Rules.div_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) 1 (Nat.cast m + 1)
   have q505 := @Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast m + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have q506 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q505 (@Eq.refl Bool true)
   have q507 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q62 q486 q506
   have q508 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast m + 1)⁻¹) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q509 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (Eq.trans q504 q507) q508
   have q510 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast m + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q511 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q50 q509 q510
   have q516 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q517 := @Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q58 q516
   have q521 := fun (q479 : ¬0 < note m) => have q512 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ q511 (Cash.Proof.negLT _ _ _ q479) :); have q515 := (fun
     (q503 : @Cash.Proof.Holds ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((Nat.cast m + 1)⁻¹) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) => have q513 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q503 q512 q508 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q513 :) :); have q518 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q128 (Or.resolve_left q502 q515) q517 :); have q519 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ q484 q518 q492 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q519 :)
   have q522 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q478 (Classical.byContradiction q521)
   have q523 := @Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have q524 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q523 rfl
   have q525 := @Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q522 q111 q524
   have q526 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q527 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f
     (k + 1)) + Complex.ofReal (note m) * f m‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1))‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have q528 := @Cash.Proof.right1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q526 q527
   have q529 := @Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ _ q525 q464 q528
   have q530 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q531 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have q532 := @Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q530 q531
   have q533 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have q534 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q466 q532 q533
   have q536 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q537 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ q536 q471 q51
   have q540 := fun (q4 : ¬‖∑ k ∈ Finset.Ico n m, Complex.ofReal (note k) * (f k - f (k + 1))‖ ≤ 2 * note n) => have q438 := (@Cash.Proof.certify _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q437 (Cash.Proof.negLE _ _ _ q4) :); have q444 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q433 q438 q443 :); have q470 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ _ q444 q464 q469 :); have q475 := (fun (q23 : @Cash.Proof.Holds ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (note m) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|note m|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) => have q473 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ q23 q470 q472 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q473 :) :);
     have q535 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q444 q529 q534 :); have q538 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left q22 q475) q535 q537 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) q538 :)
   exact Eq.mpr (id q3) (Classical.byContradiction q540))

lemma probe_bound (ha : 0 < a) (n : ℕ) (u : ℝ) :
    ‖(beat ha n).probe u‖ * mass n * ‖tone u a - 1‖ ≤ 2 * note n := by
  have mp : 0 < mass n := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                              let q3 := Cash.Proof.pre (mass n) 1 Cash.Proof.eps
                              have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) q4
                              have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                              have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                              have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q11
                              have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)))
                              have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) q12 q13
                              have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (mass_ge n)
                              have q16 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q15 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q9 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                              have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              have q18 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                              have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q17 q18
                              have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (@Cash.Rules.natNonneg ℝ q2 n)
                              have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q22 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                              have q23 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q16 q20 (Cash.Proof.left0 _ _ _ _ _ q21 q22)
                              have q24 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q26 := fun (q1 : ¬0 < mass n) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q23 q24 :);
                                (Cash.Proof.hfalse q25 :)
                              exact Classical.byContradiction q26)
  rw [norm_sub_rev,
    show ‖(beat ha n).probe u‖ * mass n = ‖(beat ha n).probe u * mass n‖ by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg mp.le],
    ← norm_mul]
  apply le_trans (b := ‖∑ k ∈ span n,
    note k * (tone u (slot a k) - tone u (slot a (k+1)))‖)
  · apply le_of_eq; congr 1
    rw [Stroke.probe,beat]
    dsimp
    rw [Finset.sum_image (slot_strict ha).injective.injOn, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have shift : tone u (slot a (k+1)) = tone u (slot a k) * tone u a := by
      rw [show slot a (k+1) = slot a k + a by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := slot a (k + 1)
                                               let q3 := slot a k + a
                                               let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q6 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                               have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                               have q8 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
                                               have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q8) rfl
                                               have q10 := Cash.Proof.mulR _ _ _ _ _ _ q7 q9 (@Cash.Proof.ajs ℝ _ _ _)
                                               have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q10
                                               have q12 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q13 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                               have q14 := Cash.Proof.normAdd _ _ _ _ _ q11 (@Cash.Proof.normAtom ℝ q5 a) (Cash.Proof.left1 _ _ _ _ _ q12 q13)
                                               have q15 := Eq.trans (@Cash.Rules.castNatAdd ℝ q5 k 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNat ℝ _ 1) (@Cash.Proof.ajs ℝ _ _ _))
                                               have q16 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q17 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))
                                               have q18 := Cash.Proof.normAdd _ _ _ _ _ q15 (@Cash.Proof.normOne ℝ q5) (Cash.Proof.left0 _ _ _ _ _ q16 q17)
                                               have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q6 rfl
                                               have q20 := Cash.Proof.mulR _ _ _ _ _ _ q19 q9 (@Cash.Proof.ajs ℝ _ _ _)
                                               have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q18 q20
                                               have q22 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre a 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q25 := Cash.Proof.normSub q3 _ _ _ _ q14 (Cash.Proof.normNeg _ _ _ q21 q24) q24
                                               have q26 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q25 q4
                                               have q29 := fun (q27 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ q21 (@Cash.Proof.normNeg ℝ _ q3 _ _ q14 q24) q24) q27
                                               have q31 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                               have q32 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q31
                                               have q34 := fun (q30 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q33 := (Cash.Proof.hadd _ _ _ _ _ q30 q32 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :);
                                                 (Cash.Proof.hfalse q33 :)
                                               have q37 := fun (q1 : ¬q2 = q3) => have q35 := (Or.resolve_left (Or.imp q26 q29 (Cash.Proof.neCases _ _ _ q1)) q34 :); have q36 := (Cash.Proof.hadd _ _ _ _ _ q35 (@Cash.Proof.hz ℝ q5)
                                                 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q36 :)
                                               exact Classical.byContradiction q37)]
      simp only [tone,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
    rw [weight_slot ha, shift, mul_right_comm _ _ (mass n : ℂ), Complex.ofReal_div,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr mp.ne'),mul_assoc, mul_one_sub]
  exact oscillation (fun k => tone u (slot a k)) (fun _ => norm_tone ..) _ _ (last_ge n)

lemma note_limit : Tendsto note atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma note_pos (n : ℕ) : 0 < note n := by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                           have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                           have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q3 q4
                                           have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (@Cash.Rules.natNonneg ℝ q2 n)
                                           let q8 : ℝ := Nat.cast n + 1
                                           have q10 := fun (q7 : 0 < q8⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q3 (@Cash.Proof.azr ℝ _ _)) q7
                                           have q12 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                           have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q14
                                           have q16 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)))
                                           have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q15 q16
                                           have q19 := fun (q11 : q8 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 q11
                                           have q20 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q8))
                                           have q22 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q8⁻¹ 1 Cash.Proof.eps)
                                           have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 (@Eq.refl Bool true)
                                           have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 (q8⁻¹)) q23
                                           have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre q8⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q26 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 q8) q24) q25
                                           have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q26 (@Cash.Proof.azl ℝ _ _)
                                           have q32 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                           have q35 := fun (q1 : ¬0 < note n) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (Cash.Proof.negLT _ _ _ q1) :); have q30 := (fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.gt
                                             (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8⁻¹ 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q21 q28 q25) :); have q31 := (Or.resolve_left (Or.imp q10 q19
                                             (And.left q20)) q30 :); have q33 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q31 (Cash.Proof.right0 _ _ _ _ _ q12 q32) :);
                                             have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q33 q13 :); (Cash.Proof.hfalse q34 :)
                                           exact Classical.byContradiction q35)

lemma avoids_alias (L u : ℝ) :
    ∀ᶠ n in atTop, |u| / 2 * note n ≤ ‖tone u (L + note n) - 1‖ := by
  by_cases h : tone u L = 1
  · have t := note_limit.const_mul |u|
    rw [mul_zero] at t
    filter_upwards [t.eventually (ge_mem_nhds (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                   have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                                   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                                                   have q8 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                   have q9 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q7) q8
                                                   have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
                                                   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 q10
                                                   have q13 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q6
                                                   have q14 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                   have q16 := fun (q1 : @Not (@LT.lt ℝ _ 0 (1 / 2))) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (Cash.Proof.negLT _ _ _ q1) :);
                                                     have q15 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q13 q14 :); (Cash.Proof.hfalse q15 :)
                                                   exact Classical.byContradiction q16) : (0:ℝ)<1/2))] with n sm
    let x : ℂ := u * note n * Complex.I
    have eq : ‖x‖ = |u| * note n := by simp [x,abs_of_pos (note_pos n)]
    have add : tone u (L + note n) = tone u L * Complex.exp x := by
      simp only [tone, Complex.ofReal_add,mul_add,add_mul,Complex.exp_add,x]
    rw [add,h,one_mul]
    have e := Complex.norm_exp_sub_one_sub_id_le (show ‖x‖ ≤ 1 by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                   have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q4
                                                                   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q5 q6
                                                                   have q8 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (note n) 1 Cash.Proof.eps)
                                                                   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (|u|) _ _ _ 1 q8) rfl
                                                                   have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|u|)) (@Cash.Proof.normAtom ℝ q2 (note n)) q9
                                                                   have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |u| 1 (Cash.Proof.pre (note n) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q12 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 2) q7) (Cash.Proof.normNeg _ _ _ q10 q11) (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 sm
                                                                   have q14 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q6
                                                                   have q15 := @Cash.Proof.normAtom ℝ q2 (‖Complex.ofReal u * Complex.ofReal (note n) * Complex.I‖)
                                                                   have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ‖Complex.ofReal u * Complex.ofReal (note n) * Complex.I‖ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q17 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |u| 1 (Cash.Proof.pre (note n) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                     (Cash.Proof.pre ‖Complex.ofReal u * Complex.ofReal (note n) * Complex.I‖ 1 Cash.Proof.eps))
                                                                   have q18 := Cash.Proof.normSub _ _ _ _ _ q10 (Cash.Proof.normNeg _ _ _ q15 q16) q17
                                                                   have q19 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 eq
                                                                   have q20 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q14 q19 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q21 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q21
                                                                   have q23 := Cash.Proof.normSub _ _ _ _ _ q15 q22 (@Cash.Proof.ajs ℝ _ _ _)
                                                                   have q25 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                                   have q26 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |u| 1 (Cash.Proof.pre (note n) 1 Cash.Proof.eps)))
                                                                   have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ‖Complex.ofReal u * Complex.ofReal (note n) * Complex.I‖ 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q28 := @Cash.Proof.azr ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |u| 1 (Cash.Proof.pre
                                                                     (note n) 1 Cash.Proof.eps))))
                                                                   have q29 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q25 q26) q27 q28
                                                                   have q32 := fun (q1 : ¬‖x‖ ≤ 1) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :);
                                                                     have q30 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q20 q24 q29 :); have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q30 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q31 :)
                                                                   exact Classical.byContradiction q32))
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := Complex.exp x - 1
     let q4 := ‖q3‖
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q7 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q6
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q7 q8
     have q10 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (note n) 1 Cash.Proof.eps)
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (|u|) _ _ _ 1 q10) rfl
     have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|u|)) (@Cash.Proof.normAtom ℝ q5 (note n)) q11
     let q13 := Cash.Proof.pre |u| 1 (Cash.Proof.pre (note n) 1 Cash.Proof.eps)
     have q14 := @Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q9) (Cash.Proof.normNeg _ _ _ q12 q14) (@Cash.Proof.aj ℝ _ _ _)
     have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 sm
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q13) rfl
     have q19 := Cash.Proof.mulL _ _ _ _ _ _ q17 q18 (@Cash.Proof.aj ℝ _ _ _)
     have q20 := Cash.Proof.hmul _ _ _ _ _ q16 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q19
     have q21 := @norm_nonneg ℂ SeminormedAddCommGroup.toSeminormedAddGroup x
     have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q21
     let q23 := ‖Complex.ofReal u * Complex.ofReal (note n) * Complex.I‖
     let q24 := Cash.Proof.pre q23 1 Cash.Proof.eps
     have q25 := Cash.Proof.preL (note n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q24)
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL (|u|) _ _ _ 1 q25) (@Eq.refl Bool true)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q24) rfl
     let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     let q29 := Cash.Proof.pre |u| 1 (Cash.Proof.pre (note n) 1 q24)
     have q30 := @Cash.Proof.ajs ℝ q5 q28 (Cash.Proof.leaf ⟨0, 2, 0⟩ q29)
     have q31 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q20 q22 (Cash.Proof.mulL _ _ _ _ _ _ q27 q26 q30)
     have q32 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre |u| 1 Cash.Proof.eps)
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q32 rfl
     have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|u|)) q7 q33
     have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (|u|) _ _ _ 1 q10) rfl
     have q36 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 (|u|) 2) q34) (@Cash.Proof.normAtom ℝ q5 (note n)) q35
     let q37 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q38 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q38
     have q40 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q13) rfl
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q37) (@Eq.refl Bool true)
     let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q45 := Cash.Proof.leaf ⟨0, 2, 0⟩ q37
     have q46 := Cash.Proof.mulL _ _ _ _ _ _ q42 q43 (@Cash.Proof.aj ℝ q5 q44 q45)
     have q48 := @norm_sub_rev ℂ SeminormedAddCommGroup.toSeminormedAddGroup x q3
     let q49 := Cash.Proof.pre ‖x - q3‖ 1 Cash.Proof.eps
     have q50 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (‖x - q3‖)) q50
     let q52 := Cash.Proof.pre ‖q3 - x‖ 1 Cash.Proof.eps
     have q53 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
     have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (‖q3 - x‖)) q51 q53
     have q55 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q54 q48
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q52) (@Eq.refl Bool true)
     have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q49) (@Eq.refl Bool true)
     let q58 := Cash.Proof.leaf ⟨0, 2, 0⟩ q49
     have q59 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q52) q58
     have q60 := Cash.Proof.heqMul _ _ _ q55 (Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q59)
     have q62 := @Cash.Proof.normPowOne ℝ _ q23 q28 (@Cash.Proof.normAtom ℝ q5 q23)
     have q63 := Cash.Proof.preB q23 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
     have q65 := @Cash.Proof.cLeaf ℝ q5 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q66 := @Cash.Proof.normNeg ℝ _ (‖q3 - x‖) (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) (@Cash.Proof.normAtom ℝ q5 (‖q3 - x‖)) q65
     let q67 := Cash.Proof.pre q23 2 Cash.Proof.eps
     have q68 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67) (Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
     have q69 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q62 q64) q66 q68
     have q70 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q69 e
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q52) rfl
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q67) (@Eq.refl Bool true)
     let q73 := Cash.Proof.leaf ⟨2, 0, 0⟩ q67
     have q74 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ q52) q73
     have q75 := Cash.Proof.hmul _ _ _ _ _ q70 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q71 q72 q74)
     have q76 := @Cash.Proof.cLeaf ℝ q5 q52 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q77 := @Cash.Proof.left1 ℝ _ q44 (Cash.Proof.leaf ⟨2, 0, 0⟩ q52) (Cash.Proof.leaf ⟨0, 2, 0⟩ q52) Cash.Proof.z q44 q76 (@Cash.Proof.azr ℝ q5 q44)
     have q78 := Cash.Proof.right0 _ _ _ _ _ q77 (@Cash.Proof.aj ℝ q5 q44 q73)
     have q79 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q44 q73) (Cash.Proof.node q45 q58)
     have q81 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
     have q83 := @Cash.Proof.normNeg ℝ _ q23 q28 q82 (@Cash.Proof.normAtom ℝ q5 q23) q81
     have q84 := Cash.Proof.normSub _ _ _ _ _ q12 q83 (@Cash.Proof.aj ℝ q5 q44 q82)
     have q85 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q84 eq
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (|u|) _ _ _ 1 q25) rfl
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q63 rfl
     have q88 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ q67)
     have q89 := Cash.Proof.heqMul _ _ _ q85 (Cash.Proof.mulL _ _ _ _ _ _ q86 q87 q88)
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q67) rfl
     have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) (@Eq.refl Bool true)
     let q92 := Cash.Proof.leaf ⟨2, 0, 0⟩ q29
     have q93 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ q67) q92
     have q94 := Cash.Proof.heqMul _ _ _ q89 (Cash.Proof.mulL _ _ _ _ _ _ q90 q91 q93)
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q13) rfl
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) (@Eq.refl Bool true)
     let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
     have q98 := Cash.Proof.mulL _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj ℝ q5 q97 q28)
     have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q23) q39 (@Cash.Proof.ajs ℝ _ q28 _)
     have q100 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q101 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q37) q28 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) q82 Cash.Proof.z Cash.Proof.z Cash.Proof.z q100 q81 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
     have q103 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.node q82 q102)
     have q104 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q102 q82) q103
     have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (‖x - q3‖)) (Cash.Proof.normNeg _ _ _ q99 q101) q104
     have q106 := @norm_sub_norm_le ℂ NonUnitalSeminormedRing.toSeminormedAddCommGroup x q3
     have q107 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q105 q106
     have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q37) rfl
     have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
     have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q49) rfl
     let q111 := Cash.Proof.leaf ⟨0, 2, 0⟩ q24
     let q112 := Cash.Proof.leaf ⟨2, 0, 0⟩ q49
     have q113 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ q5 q111 q112)
     let q114 := Cash.Proof.leaf ⟨2, 0, 0⟩ q37
     have q115 := @Cash.Proof.aj ℝ q5 q114 (Cash.Proof.node q111 q112)
     have q116 := Cash.Proof.hmul _ _ _ _ _ q107 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q108 q113 q115)
     have q117 := @Cash.Proof.aLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     let q118 := Cash.Proof.node q82 q112
     have q119 := @Cash.Proof.right0 ℝ _ q111 q112 q28 q82 q118 q117 (@Cash.Proof.aj ℝ q5 q82 q112)
     have q120 := Cash.Proof.right1 _ _ _ _ _ q119 (@Cash.Proof.aj ℝ q5 q114 q118)
     have q121 := @Cash.Proof.aj ℝ q5 q97 (Cash.Proof.node q114 q118)
     have q122 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q85 q98) q116 (Cash.Proof.left1 _ _ _ _ _ q120 q121)
     have q123 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q94 q122 (@Cash.Proof.both ℝ _ _ q92 q97 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ q97) (@Cash.Proof.aj ℝ _ q92 _) (@Cash.Proof.aj ℝ _ _ _))
     have q124 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q125 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q126 := @Cash.Proof.right1 ℝ _ q82 q112 q58 Cash.Proof.z q82 q125 (@Cash.Proof.azr ℝ q5 q82)
     have q127 := @Cash.Proof.both ℝ _ q45 q58 q114 q118 Cash.Proof.z q82 q82 q124 q126 (@Cash.Proof.azl ℝ q5 q82)
     have q128 := @Cash.Proof.right1 ℝ _ q92 (Cash.Proof.node q114 q118) (Cash.Proof.node q45 q58) q82 (Cash.Proof.node q92 q82) q127 (@Cash.Proof.aj ℝ q5 q92 q82)
     have q129 := @Cash.Proof.cLeaf ℝ q5 q67 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q130 := @Cash.Proof.both ℝ _ q44 q73 q97 (Cash.Proof.leaf ⟨0, 2, 0⟩ q67) Cash.Proof.z Cash.Proof.z Cash.Proof.z q14 q129 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q131 := Cash.Proof.both _ _ _ _ _ _ _ q130 q128 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q92 q82))
     have q134 := fun (q1 : ¬|u| / 2 * note n ≤ q4) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q36 q39 q40) (Cash.Proof.negLE _ _ _ q1) :); have q47 := (Cash.Proof.hmul _ _ _ _ _ q41
       (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q46 :); have q61 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q47 q60 (@Cash.Proof.both ℝ _ q44 q45 _ q58 _ _ _ (@Cash.Proof.aj ℝ _ q44 _) (@Cash.Proof.aj ℝ _ q45 q58)
       (@Cash.Proof.aj ℝ _ _ _)) :); have q80 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q61 q75 (Cash.Proof.left0 _ _ _ _ _ q78 q79) :);
       have q132 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q80 q123 q131 :); have q133 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q31 q132 (@Cash.Proof.both ℝ _ _ q28 q92 q82 _ _ _
       (@Cash.Proof.cLeaf ℝ _ q29 _ _ (@Eq.refl Bool true)) q81 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q133 :)
     exact Classical.byContradiction q134)
  · have t : Tendsto (fun n => tone u (L + note n)) atTop (𝓝 (tone u L)) := by
      unfold tone
      apply Tendsto.cexp
      have a := note_limit.const_add L
      rw [add_zero] at a
      exact (a.ofReal.const_mul _).mul_const _
    exact ((note_limit.const_mul (|u| / 2)).eventually_lt (t.sub_const 1).norm
      (by rw [mul_zero]; exact norm_pos_iff.mpr (sub_ne_zero.mpr h))).mono (fun _ => le_of_lt)

lemma mass_limit : Tendsto mass atTop atTop :=
  tendsto_atTop_mono (fun n => by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q5 := Cash.Proof.both _ _ _ _ _ _ _ q3 q4 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q5
                                   have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (mass n) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                     (Nat.cast n) 1 Cash.Proof.eps)))
                                   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) q6 q7
                                   have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (mass_ge n)
                                   have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (mass n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) q10
                                   have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (mass n) 1 Cash.Proof.eps))
                                   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q11 q12
                                   have q17 := fun (q1 : ¬Nat.cast n ≤ mass n) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); have q15 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2
                                     (⟨1, 0, 0⟩) rfl) q14 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q16 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q15
                                     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) q10
                                     (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q16 :)
                                   exact Classical.byContradiction q17)) tendsto_natCast_atTop_atTop

end Harm

open Harm

theorem wash {L : ℝ} (h : 1 ≤ L) (B : ℝ) : Nonempty (Wash L B) := by
  have hp (n) : 0 < L + note n := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                                      have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre L 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                      have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 L) q4 q5
                                      have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 h
                                      have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                      have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (note n) 1 Cash.Proof.eps))
                                      have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (note n)) q8 q9
                                      have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 (note_pos n)
                                      have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (note n) 1 Cash.Proof.eps))
                                      have q13 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q11 q12
                                      have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (note n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre L 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                      have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ L _ _ _ _ (@Cash.Proof.normAtom ℝ q2 L) (@Cash.Proof.normAtom ℝ q2 (note n)) (@Cash.Proof.ajs ℝ _ _ _)) q16
                                      have q18 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (note n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre L 1 Cash.Proof.eps)))
                                      have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q17 q18
                                      have q22 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q23 := Cash.Proof.both _ _ _ _ _ _ _ q22 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                      have q25 := fun (q1 : ¬0 < L + note n) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (Cash.Proof.negLT _ _ _ q1) :); have q21 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q13 q20
                                        (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q14 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q21 q23 :);
                                        (Cash.Proof.hfalse q24 :)
                                      exact Classical.byContradiction q25)
  refine ⟨fun n => beat (hp n) n, ?_, ?_, ?_⟩
  · filter_upwards [ready B] with n hn
    obtain ⟨g,r⟩ := hn _ (hp n) (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                     have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                                     have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre L 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 L) q4 q5
                                     have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 h
                                     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                     have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (note n) 1 Cash.Proof.eps))
                                     have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (note n)) q8 q9
                                     have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 (note_pos n)
                                     have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (note n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre L 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                     have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ L _ _ _ _ (@Cash.Proof.normAtom ℝ q2 L) (@Cash.Proof.normAtom ℝ q2 (note n)) (@Cash.Proof.ajs ℝ _ _ _)) q14
                                     have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (note n) 1 Cash.Proof.eps))
                                     have q17 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (note n) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                       (Cash.Proof.pre L 1 Cash.Proof.eps))
                                     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q15 (Cash.Proof.right0 _ _ _ _ _ q16 q17)
                                     have q21 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q22 := Cash.Proof.both _ _ _ _ _ _ _ q21 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                     have q24 := fun (q1 : ¬1 ≤ L + note n) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :); have q20 := (Cash.Proof.hadd _ _ _ _ _ q11 q19
                                       (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q12 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q20 q22 :);
                                       (Cash.Proof.hfalse q23 :)
                                     exact Classical.byContradiction q24))
    exact ⟨g.mono (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                       have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                       have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (note n) 1 Cash.Proof.eps))
                       have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (note n)) q3 q4
                       have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (note_pos n)
                       have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre L 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (note n) 1 Cash.Proof.eps))
                       have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 L) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ L _ _ _ _ (@Cash.Proof.normAtom ℝ q2 L) (@Cash.Proof.normAtom ℝ q2 (note n))
                         (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z))) (Cash.Proof.right1 _ _ _ _ _ q7 q8)
                       have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (note n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q13 := fun (q1 : ¬L ≤ L + note n) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q6 q10 q11) :)
                       exact Classical.byContradiction q13)),r⟩
  · simp_rw [fee]
    exact (note_limit.const_add L).div_atTop mass_limit
  · intro u
    split
    · subst u
      apply tendsto_const_nhds.congr
      intro n
      rw [Stroke.probe]
      simp_rw [tone_zero,mul_one, ← Complex.ofReal_sum, Stroke.total, Complex.ofReal_one]
    rename_i hu
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := 4 / |u|)).div_atTop mass_limit)

    filter_upwards [avoids_alias L u] with n hn
    have m := mass_ge n
    rw [le_div_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         let q3 := Cash.Proof.pre (mass n) 1 Cash.Proof.eps
                         have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) q4
                         have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                         have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                         have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q11
                         have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)))
                         have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (mass n)) q12 q13
                         have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 m
                         have q16 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q15 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q9 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                         have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q18 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                         have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q17 q18
                         have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (@Cash.Rules.natNonneg ℝ q2 n)
                         have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q22 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                         have q23 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q16 q20 (Cash.Proof.left0 _ _ _ _ _ q21 q22)
                         have q24 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q26 := fun (q1 : ¬0 < mass n) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q23 q24 :);
                           (Cash.Proof.hfalse q25 :)
                         exact Classical.byContradiction q26)), le_div_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                 let q4 := Cash.Proof.pre u 1 Cash.Proof.eps
                                                                                 have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 u) q5
                                                                                 have q7 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                                                 have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q6 q7
                                                                                 have q9 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt u 0) => Cash.Proof.certify _ _ _ _ q8 q2
                                                                                 have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                 have q12 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                                 have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 u) q11 q12
                                                                                 have q14 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 u) => Cash.Proof.certify _ _ _ _ q13 q10
                                                                                 let q16 := Cash.Proof.pre |u| 1 Cash.Proof.eps
                                                                                 have q17 := @Cash.Proof.cLeaf ℝ q3 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|u|)) q17
                                                                                 have q19 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                                                                                 have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q18 q19
                                                                                 have q22 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 u))
                                                                                 have q23 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 have q24 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                                 have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|u|)) (Cash.Proof.normNeg _ _ _ q6 q23) q24
                                                                                 have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (And.left q22)
                                                                                 have q27 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
                                                                                 have q29 := @Cash.Proof.cLeaf ℝ q3 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 have q33 := And.left (And.right (@Cash.Rules.abs_rule ℝ q3 u))
                                                                                 have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ u _ _ _ (@Cash.Proof.normAtom ℝ q3 (|u|)) q6 (@Cash.Proof.ajs ℝ _ _ _)) q33
                                                                                 have q39 := fun (q1 : ¬0 < |u|) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (Cash.Proof.negLT _ _ _ q1) :); have q31 := (fun
                                                                                   (q15 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)) => have q28 := (Cash.Proof.hadd _ _ _ _ _ q15 q26
                                                                                   (Cash.Proof.right0 _ _ _ _ _ q23 q27) :); have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q28 q29 :); (Cash.Proof.hfalse q30 :) :);
                                                                                   have q37 := (fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)) => have q35 := (Cash.Proof.hadd _ _ _ _ _ q32 q34
                                                                                   (Cash.Proof.right0 _ _ _ _ _ q5 q27) :); have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q35 q29 :); (Cash.Proof.hfalse q36 :) :);
                                                                                   (Or.elim (Or.imp q9 q14 (Cash.Proof.neCases _ _ _ hu)) q31 q37 :)
                                                                                 exact Classical.byContradiction q39))]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := hp n
     let q3 := ‖Stroke.probe (beat q2 n) u‖
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q5 := @norm_nonneg ℂ SeminormedAddCommGroup.toSeminormedAddGroup (Stroke.probe (beat q2 n) u)
     let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q7 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) q5
     have q8 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q9 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
     have q10 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q11 := Cash.Proof.both _ _ _ _ _ _ _ q8 q10 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q11
     let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (mass n) 1 Cash.Proof.eps)
     have q14 := @Cash.Proof.ajs ℝ q6 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
     have q15 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q13)
     have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (mass n)) q12 (Cash.Proof.right1 _ _ _ _ _ q14 q15)
     have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 m
     have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q19 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
     have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) q18 q19
     have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (@Cash.Rules.natNonneg ℝ q6 n)
     have q22 := Cash.Proof.hadd _ _ _ _ _ q17 q21 (@Cash.Proof.left1 ℝ _ _ _ _ q13 _ (@Cash.Proof.left0 ℝ _ _ q13 _ _ q13 (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azl ℝ _ q13)) (@Cash.Proof.aj ℝ _ _ q13))
     have q23 := Cash.Proof.right0 _ _ _ _ _ q8 (@Cash.Proof.azl ℝ q6 q13)
     have q24 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) q22 q23
     have q25 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (mass n) 1 Cash.Proof.eps)
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q25) rfl
     have q27 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q7 q24 q26
     have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q30 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q29
     have q31 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre |u| 1 Cash.Proof.eps)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q31 rfl
     have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|u|)) q30 q32
     let q34 := Cash.Proof.pre (note n) 1 Cash.Proof.eps
     have q35 := Cash.Proof.preL (|u|) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q34)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q35 rfl
     have q37 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 (|u|) 2) q33) (@Cash.Proof.normAtom ℝ q6 (note n)) q36
     let q38 := Cash.Proof.pre |u| 1 q34
     have q39 := @Cash.Proof.cLeaf ℝ q6 q38 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     let q40 := ‖tone u (L + note n) - 1‖
     let q41 := Cash.Proof.pre q40 1 Cash.Proof.eps
     have q42 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (Cash.Proof.leaf ⟨0, 1, 1⟩ q38)
     have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q40) (Cash.Proof.normNeg _ _ _ q37 q39) q42
     have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 hn
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q38) rfl
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q41) (@Eq.refl Bool true)
     have q47 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.leaf ⟨2, 0, 0⟩ q41)
     have q48 := Cash.Proof.hmul _ _ _ _ _ q44 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q45 q46 q47)
     have q49 := Cash.Proof.preL (mass n) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q38)
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q49) (@Eq.refl Bool true)
     have q51 := @Cash.Proof.preL ℝ _ (mass n) Cash.Proof.eps q41 q41 1 (@Cash.Proof.epsL ℝ q6 q41)
     have q52 := @Cash.Proof.preL ℝ _ q3 (Cash.Proof.pre (mass n) 1 Cash.Proof.eps) q41 (Cash.Proof.pre (mass n) 1 q41) 1 q51
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q52 (@Eq.refl Bool true)
     have q54 := Cash.Proof.mulR _ _ _ _ _ _ q50 q53 (@Cash.Proof.aj ℝ _ _ _)
     have q55 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q27 q48 q54
     have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q57 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
     have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (note n)) q56 q57
     have q59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q58 (note_pos n)
     have q60 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre |u| 1 Cash.Proof.eps)
     have q61 := Cash.Proof.preL q3 _ _ _ 1 (Cash.Proof.preL (mass n) _ _ _ 1 q60)
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
     have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ q3 _ _ q13 _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ q6 (mass n)) q26) (@Cash.Proof.normAtom ℝ q6 (|u|)) q62
     have q64 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 4) q64
     have q66 := Cash.Proof.normSub _ _ _ _ _ q63 q65 (@Cash.Proof.ajs ℝ _ _ _)
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     let q69 := Cash.Proof.pre q3 1 (Cash.Proof.pre (mass n) 1 (Cash.Proof.pre |u| 1 Cash.Proof.eps))
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q6 q69) (@Eq.refl Bool true)
     have q71 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 3⟩ q69)
     have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q34) rfl
     have q74 := Cash.Proof.preR (|u|) _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q34)
     have q75 := Cash.Proof.preR q3 _ _ _ 1 (Cash.Proof.preR (mass n) _ _ _ 1 q74)
     have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q75 (@Eq.refl Bool true)
     have q77 := Cash.Proof.mulR _ _ _ _ _ _ q73 q76 (@Cash.Proof.ajs ℝ _ _ _)
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q6 q34) rfl
     let q80 := Cash.Proof.pre q3 1 (Cash.Proof.pre (mass n) 1 q38)
     have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q80) (@Eq.refl Bool true)
     have q82 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q80) (Cash.Proof.leaf ⟨0, 4, 0⟩ q34)
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q34) rfl
     have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 (note n)) q84
     have q86 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 (mass n)) q26
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
     have q88 := Cash.Proof.normMul _ _ _ _ _ q86 (@Cash.Proof.normAtom ℝ q6 q40) q87
     let q89 := Cash.Proof.pre q3 1 (Cash.Proof.pre (mass n) 1 q41)
     have q90 := @Cash.Proof.cLeaf ℝ q6 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q91 := Cash.Proof.normSub _ _ _ _ _ q85 (Cash.Proof.normNeg _ _ _ q88 q90) (@Cash.Proof.ajs ℝ _ _ _)
     have q92 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q91 (probe_bound q2 n u)
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q89) (@Eq.refl Bool true)
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q34) rfl
     have q95 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ q89) (Cash.Proof.leaf ⟨4, 0, 0⟩ q34)
     have q96 := Cash.Proof.hmul _ _ _ _ _ q92 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q93 q94 q95)
     have q99 := fun (q1 : ¬q3 * mass n * |u| ≤ 4) => have q67 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q66 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q72 := (Cash.Proof.hmul _ _ _ _ _ q67 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 3⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q68 q70 q71) :); have q78 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q59 q72 q77 :); have q83 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q78 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q81 q79 q82) :); have q97 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q83 q96 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ q34 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q98 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q55 q97 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q80 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.cLeaf ℝ _ q89 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q98 :)
     exact Classical.byContradiction q99)

end OAI.NumberTheory.RankCircuits.DES
