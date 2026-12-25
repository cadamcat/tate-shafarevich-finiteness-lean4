-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect
public import OAI.NumberTheory.EllipticRank.Inv.Pay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open scoped BigOperators

variable {P : Palette}

/-- Smoothing setup: cost function on bags (free commutative monoid),
with bounded increments in working range. Also a target workload: k copies of one bag. -/
structure Window (P : Palette) (ι : Type*) [Fintype ι] where
  cost : Multiset ι → ℝ
  zero : cost 0 = 0
  lip (s : Multiset ι) (i : ι) (size : s.card ≤ P.s.T ^ 60) :
    |cost (s + {i}) - cost s| ≤ (P.s.M : ℝ) ^ 24
  card : Fintype.card ι ≤ P.s.M ^ 3
  ray : Multiset ι
  size : ray.card ≤ 2 * P.s.T
  k : ℕ
  lo : P.s.T ^ 12 ≤ k
  hi : k ≤ P.s.T ^ 30

namespace Window

variable {ι : Type*} [Fintype ι]
variable (w : Window P ι)

def width (P : Palette) := P.s.T ^ 7

/-- Noise: multiplicity from 0 to width−1 per generator. -/
abbrev Box (P : Palette) (ι : Type*) := ι → Fin (width P)

instance : NeZero (width P) := ⟨(show 0 < width P by unfold width; (set_option backward.isDefEq.respectTransparency false in
                                                                    have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                    have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                                                    have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                    have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                    have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                    have q7 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                    have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q5 q6) (Grains.Proof.head _ _ _ _ q7)
                                                                    have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q7))
                                                                    have q10 := Grains.Proof.pre_pos _ 7 _ q9 Grains.Proof.eps_pos
                                                                    let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                    have q12 := @RankCircuits.Cash.Rules.castNatPow ℝ q11 (Scale.T P.s) 7
                                                                    have q13 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                                                                    let q14 : ℝ := Nat.cast (Scale.T P.s)
                                                                    have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 1 1 q13) rfl
                                                                    have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q15
                                                                    have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 2 1 q13) rfl
                                                                    have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q14) q17
                                                                    have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 3 3 q13) rfl
                                                                    have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                                                    have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 6 1 q13) rfl
                                                                    have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q14) q21
                                                                    have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre q14 7 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q24 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q12 q22) q23
                                                                    have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q11) q24 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                                    have q27 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre q14 7 RankCircuits.Cash.Proof.eps)
                                                                    have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                                                    have q30 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                    have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q33 := fun (q1 : ¬0 < Scale.T P.s ^ 7) => have q26 := (@RankCircuits.Cash.Proof.sendCmp ℝ q11 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge
                                                                      (Scale.T P.s ^ 7) 0 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q29 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q10 rfl)
                                                                      (RankCircuits.Cash.Proof.certify _ _ _ _ q25 q26) q28 :); have q32 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q29 q30 q31 :); (RankCircuits.Cash.Proof.hfalse q32 :)
                                                                    exact Classical.byContradiction q33)).ne'⟩
instance : NeZero w.k := ⟨(show 0 < w.k by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                            have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                            have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                            have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                            have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                            have q7 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                            have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q5 q6) (Grains.Proof.head _ _ _ _ q7)
                                            have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q7))
                                            have q10 := Grains.Proof.pre_pos _ 12 _ q9 Grains.Proof.eps_pos
                                            let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            have q12 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Nat.cast w.k)
                                            have q13 := @RankCircuits.Cash.Rules.castNatPow ℝ q11 (Scale.T P.s) 12
                                            have q14 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                                            let q15 : ℝ := Nat.cast (Scale.T P.s)
                                            have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 1 1 q14) rfl
                                            have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q16
                                            have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 2 1 q14) rfl
                                            have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q15) q18
                                            have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 3 3 q14) rfl
                                            have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                            have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 6 6 q14) rfl
                                            have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                            have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre q15 12 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q25 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q13 q23) q24
                                            have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q12 q25 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                            have q27 := @RankCircuits.Cash.Proof.sendCmp ℝ q11 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Scale.T P.s ^ 12) w.k (@lo P ι qi1 w)
                                            have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast w.k) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q30 := @RankCircuits.Cash.Proof.azl ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast w.k) 1 RankCircuits.Cash.Proof.eps))
                                            have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q11) (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q29) q30
                                            have q33 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre q15 12 RankCircuits.Cash.Proof.eps)
                                            have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 rfl
                                            have q36 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                            have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q39 := fun (q1 : ¬0 < w.k) => have q28 := (@RankCircuits.Cash.Proof.sendCmp ℝ q11 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge w.k 0
                                              (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q32 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q26 q27)
                                              (RankCircuits.Cash.Proof.certify _ _ _ _ q31 q28) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                                              have q35 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q10 rfl) q32 q34 :); have q38 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q35 q36 q37 :);
                                              (RankCircuits.Cash.Proof.hfalse q38 :)
                                            exact Classical.byContradiction q39)).ne'⟩

/-- Ray multiplicity 0 through k−1, and noise. -/
abbrev Spin := Fin w.k × Box P ι

def noise (b : Box P ι) : Multiset ι :=
  ∑ i, (b i).val • ({i} : Multiset ι)

theorem noise_count (b : Box P ι) :
    (noise b).card ≤ Fintype.card ι * width P := by
  simp [noise]

  exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => (b i).isLt.le)).trans (by simp)

theorem noise_update [DecidableEq ι] (b : Box P ι) (i : ι) (j) :
    noise (Function.update b i j) = noise (Function.update b i 0) + j.val • ({i} : Multiset ι) := by
  unfold noise
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  conv => rhs; lhs; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Function.update_self,Function.update_self,Fin.val_zero,zero_smul,add_zero]
  exact congrArg (· + _) (Finset.sum_congr rfl (fun k h => by
    rw [Function.update_of_ne (Finset.mem_erase.mp h).1,Function.update_of_ne (Finset.mem_erase.mp h).1]))

include w in
theorem noise_bound (b : Box P ι) : (noise b).card ≤ P.s.T ^ 8 := by
  refine (noise_count b).trans ?_
  unfold width
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.T P.s
   let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q4 := @RankCircuits.Cash.Rules.castNatMul ℝ q3 (Fintype.card ι) (q2 ^ 7)
   have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (Fintype.card ι))
   have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
   let q7 : ℝ := Nat.cast q2
   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
   have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q6) rfl
   have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q7) q10
   have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q6) rfl
   have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
   have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 1 q6) rfl
   have q15 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q7) q14
   have q16 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 q2 7) q15
   let q17 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card ι)) 1 RankCircuits.Cash.Proof.eps
   have q18 := RankCircuits.Cash.Proof.preR q7 _ _ _ 7 (@RankCircuits.Cash.Proof.epsR ℝ q3 q17)
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   have q20 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 q16 q19
   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 4 q6) rfl
   have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q7 2 _ _ q9 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q7 _ _ _ 2 2 q6) rfl)) q21
   have q23 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 q2 8) q22
   have q24 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q23 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q26 := RankCircuits.Cash.Proof.pre q7 8 RankCircuits.Cash.Proof.eps
   have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
   have q29 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q27 q28
   have q30 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (q2 ^ 8)) RankCircuits.Cash.Proof.eps) _ _ q24 q29
   have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q4 q20) q30 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q33 := P.s.M
   let q34 : ℝ := Nat.cast q33
   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q34 _ _ _ 2 1 q6) rfl
   have q36 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q6) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q34) q35
   have q37 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 q33 3) q36
   have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q34 3 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
   have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q37 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q38) q39
   have q41 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Fintype.card ι) (q33 ^ 3) (@card P ι qi1 w)
   have q42 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q43 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q42
   have q44 := Grains.Proof.lower _ _ _ q43 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q45 := Grains.Proof.lower _ _ _ q44 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q46 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q47 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q48 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q45 q46) (Grains.Proof.head _ _ _ _ q47)
   have q49 := Grains.Proof.lower _ _ _ q48 (@Grains.Proof.head q34 q7 1000000 _ (@Grains.Proof.tail _ q34 64 _ q47))
   have q50 := Grains.Proof.pre_pos _ 7 _ q49 Grains.Proof.eps_pos
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 rfl
   let q52 := RankCircuits.Cash.Proof.pre q7 7 RankCircuits.Cash.Proof.eps
   have q53 := RankCircuits.Cash.Proof.preL q34 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q3 q52)
   have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
   let q55 := RankCircuits.Cash.Proof.pre q7 7 q17
   let q56 := RankCircuits.Cash.Proof.pre q34 3 q52
   let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   have q58 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55) q57
   have q59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q51 q54 q58
   have q60 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q40 q41) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q50 rfl) q59
   have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q63 := @RankCircuits.Cash.Proof.left1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55) RankCircuits.Cash.Proof.z
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q61 q62
   let q64 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   have q65 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q64
   have q66 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q64) q57
   have q67 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q63 q65) q66
   have q69 := Grains.Proof.step _ _ _ q48 (@Grains.Proof.head q34 q7 1000000 _ (@Grains.Proof.tail _ q34 64 _ q47)) 7 8 _ 1 _ _ (Grains.Proof.nil q7) rfl
   have q70 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q45 q46) (Grains.Proof.head _ _ _ _ q47) 3 0 _ 999997 q52 q26 q69 rfl
   have q71 := Grains.Proof.step _ _ _ q45 q46 0 0 _ 63999808 q56 q26 q70 rfl
   have q72 := Grains.Proof.step _ _ _ q44 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047993856 q56 q26 q71 rfl
   have q73 := Grains.Proof.step _ _ _ q43 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535803392 q56 q26 q72 rfl
   have q74 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q42 0 0 _ 65535803392 q56 q26 q73 rfl
   let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
   have q76 := Grains.Proof.repay 1000000 65535803392 13 q56 q26 (RankCircuits.Cash.Proof.node q75 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q56))
     (Grains.Proof.b_one 1000000 rfl) q74 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q77 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q3 q26) rfl
   have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q56) rfl
   let q80 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56
   have q81 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q26) q80
   have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q79 q81
   have q83 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q76 q77 q82
   have q84 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q85 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q83 q84 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q80 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q80))
   have q86 := Grains.Proof.pre_pos _ 8 _ q49 Grains.Proof.eps_pos
   have q87 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q86 rfl
   have q88 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q75
   have q89 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q26 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q90 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q75) q80
   have q91 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q89 q88) q90
   have q92 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q85 q87 q91
   have q94 := fun (q1 : ¬Fintype.card ι * q2 ^ 7 ≤ q2 ^ 8) => have q32 := (RankCircuits.Cash.Proof.certify _ _ _ _ q31 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ rfl (@RankCircuits.Cash.Proof.negLE ℕ _ _ _ q1)) :);
     have q68 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q32 q60 q67 :); have q93 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q68 q92
     (@RankCircuits.Cash.Proof.both ℝ _ _ q57 _ q80 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q64 _ q75 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q26 _ _ rfl) q28)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q56 _ _ rfl) q28) :); (RankCircuits.Cash.Proof.hfalse q93 :)
   exact Classical.byContradiction q94)

theorem ray_bound {m} (h : m ≤ w.k) :
    (m • w.ray).card ≤ P.s.T ^ 33 := by
  rw [Multiset.card_nsmul]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Multiset.card w.ray
   let q3 := Scale.T P.s
   let q4 := q3 ^ 33
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast m)
   have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast q2)
   let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
   have q9 := RankCircuits.Cash.Proof.preL (Nat.cast m) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q8)
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
   have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 q7 q10
   have q12 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q5 m q2) q11
   have q13 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   let q14 : ℝ := Nat.cast q3
   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 1 1 q13) rfl
   have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q15
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 2 2 q13) rfl
   have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 4 4 q13) rfl
   have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 8 8 q13) rfl
   have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 16 16 q13) rfl
   have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 32 1 q13) rfl
   have q26 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q25
   have q27 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 33) q26
   have q28 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q27 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q30 := RankCircuits.Cash.Proof.pre q14 33 RankCircuits.Cash.Proof.eps
   have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q32 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q33 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q29 q31 q32
   have q34 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q4) RankCircuits.Cash.Proof.eps) _ _ q28 q33
   have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q12 q34 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q37 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q32
   let q38 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast m) 1 RankCircuits.Cash.Proof.eps
   have q39 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
   have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 q37 q39
   have q41 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q40 (@RankCircuits.Cash.Rules.natNonneg ℝ q5 m)
   have q42 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps)
   have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q42 rfl
   have q44 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q43
   have q45 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q5 2 q3) q44
   have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
   have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q45 (RankCircuits.Cash.Proof.normNeg _ _ _ q7 q46) q47
   have q49 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (2 * q3) (@size P ι qi1 w)
   have q50 := RankCircuits.Cash.Proof.preR q14 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q38)
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q50 rfl
   have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q9 rfl
   let q53 := RankCircuits.Cash.Proof.pre q14 1 q38
   have q54 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q53) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 q8))
   have q55 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q51 q52 q54
   have q56 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q41 (RankCircuits.Cash.Proof.certify _ _ _ _ q48 q49) q55
   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 3 3 q13) rfl
   have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q14 2 _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.preB ℝ _ q14 _ _ _ 2 1 q13) rfl)) q58
   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 6 1 q13) rfl
   have q61 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q59 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q60
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 7 7 q13) rfl
   have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q61 q62
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 14 1 q13) rfl
   have q65 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q64
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 15 15 q13) rfl
   have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q66
   have q68 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 30) q67
   have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q68 (RankCircuits.Cash.Proof.normNeg _ _ _ q6 q69) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q71 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge m (q3 ^ 30) (LE.le.trans h (@hi P ι qi1 w))
   have q72 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q73 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q72
   have q74 := Grains.Proof.lower _ _ _ q73 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q75 := Grains.Proof.lower _ _ _ q74 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q76 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q77 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q78 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q75 q76) (Grains.Proof.head _ _ _ _ q77)
   have q79 := Grains.Proof.lower _ _ _ q78 (@Grains.Proof.head _ q14 1000000 _ (@Grains.Proof.tail _ _ 64 _ q77))
   have q80 := Grains.Proof.pre_pos _ 1 _ q79 Grains.Proof.eps_pos
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 30 1 q13) rfl
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q50 rfl
   let q83 := RankCircuits.Cash.Proof.pre q14 31 RankCircuits.Cash.Proof.eps
   have q84 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q83) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q53)
   have q85 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q84
   have q86 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q70 q71) (Grains.Proof.pos (⟨2, 0, 0⟩) _ q80 rfl) q85
   have q88 := Grains.Proof.step _ _ _ q78 (@Grains.Proof.head _ q14 1000000 _ (@Grains.Proof.tail _ _ 64 _ q77)) 31 33 _ 2 _ _ (Grains.Proof.nil q14) rfl
   have q89 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q75 q76) (Grains.Proof.head _ _ _ _ q77) 0 0 _ 2000000 q83 q30 q88 rfl
   have q90 := Grains.Proof.step _ _ _ q75 q76 0 0 _ 128000000 q83 q30 q89 rfl
   have q91 := Grains.Proof.step _ _ _ q74 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 4096000000 q83 q30 q90 rfl
   have q92 := Grains.Proof.step _ _ _ q73 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 131072000000 q83 q30 q91 rfl
   have q93 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q72 0 0 _ 131072000000 q83 q30 q92 rfl
   let q94 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   have q95 := Grains.Proof.repay 1000000 131072000000 13 q83 q30 (RankCircuits.Cash.Proof.node q94 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q83))
     (Grains.Proof.b_one 1000000 rfl) q93 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q96 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q5 q30) rfl
   have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q83) rfl
   let q99 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q83
   have q100 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q30) q99
   have q101 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q97 q98 q100
   have q102 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q95 q96 q101
   have q103 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q104 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q102 q103 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q105 := Grains.Proof.pre_pos _ 33 _ q79 Grains.Proof.eps_pos
   have q106 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q105 rfl
   have q107 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q30 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q108 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q107 (@RankCircuits.Cash.Proof.aj ℝ q5 q94 q99)
   have q109 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q94 q99)
   have q110 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q108 q109
   have q111 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q104 q106 q110
   have q113 := fun (q1 : ¬m * q2 ≤ q4) => have q36 := (@RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) q4 (m * q2) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q57 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q35 q36) q56 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
     have q87 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q57 q86 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q53 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q112 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q87 q111 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ q94 q99 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q30 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q83 _ _ rfl) q32) q32) :); (RankCircuits.Cash.Proof.hfalse q112 :)
   exact Classical.byContradiction q113)

/-- Resulting background (warm-up) bag. -/
def back (t : w.Spin) : Multiset ι := noise t.2 + t.1.val • w.ray

theorem back_bound (t : w.Spin) : (w.back t).card ≤ P.s.T ^ 34 := by
  rw [back,Multiset.card_add]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Multiset.card (noise t.2)
   let q3 := Multiset.card (t.1.val • w.ray)
   let q4 := Scale.T P.s
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   let q7 : ℝ := Nat.cast q4
   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
   have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q6) rfl
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 4 q6) rfl
   have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) q11
   have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 8 8 q6) rfl
   have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 16 1 q6) rfl
   have q16 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q15
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 17 17 q6) rfl
   have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
   have q19 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q4 34) q18
   have q20 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q19 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q22 := RankCircuits.Cash.Proof.pre q7 34 RankCircuits.Cash.Proof.eps
   have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q25 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q23 q24
   have q26 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (q4 ^ 34)) RankCircuits.Cash.Proof.eps) _ _ q20 q25
   let q27 : ℝ := Nat.cast q2
   let q28 : ℝ := Nat.cast q3
   let q29 := RankCircuits.Cash.Proof.pre q27 1 RankCircuits.Cash.Proof.eps
   let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29
   let q31 := RankCircuits.Cash.Proof.pre q28 1 RankCircuits.Cash.Proof.eps
   let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31
   have q33 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q27) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q28) (@RankCircuits.Cash.Proof.aj ℝ q5 q30 q32)
   have q34 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q5 q2 q3) q33
   let q35 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22
   let q36 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q35
   have q37 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q36 q30) q32
   have q38 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q30 q36) q37
   have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q34 q26 q38
   have q41 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (q4 ^ 8) (@noise_bound P ι qi1 w t.2)
   have q42 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q4 8) q12
   have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q44 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29
   have q45 := @RankCircuits.Cash.Proof.normNeg ℝ _ q27 q30 q44 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q27) q43
   let q46 := RankCircuits.Cash.Proof.pre q7 8 RankCircuits.Cash.Proof.eps
   let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q42 q45 (@RankCircuits.Cash.Proof.aj ℝ q5 q47 q44)
   have q49 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q47
   let q50 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q47
   have q51 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.aj ℝ q5 q50 q35)
   let q52 := RankCircuits.Cash.Proof.node q50 q35
   have q53 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q51 q43 (@RankCircuits.Cash.Proof.azr ℝ q5 q52)
   have q54 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.aj ℝ q5 q52 q32)
   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 32 1 q6) rfl
   have q57 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q7 16 _ _ q14 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q7 _ _ _ 16 16 q6) rfl))
     (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q56
   have q58 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q4 33) q57
   have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q60 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31
   have q61 := @RankCircuits.Cash.Proof.normNeg ℝ _ q28 q32 q60 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q28) q59
   let q62 := RankCircuits.Cash.Proof.pre q7 33 RankCircuits.Cash.Proof.eps
   have q63 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62) q60
   have q64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q58 q61 q63
   have q65 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q3 (q4 ^ 33) (ray_bound _ (LT.lt.le (@Fin.isLt w.k t.1)))
   have q67 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q68 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q67
   have q69 := Grains.Proof.lower _ _ _ q68 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q70 := Grains.Proof.lower _ _ _ q69 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q71 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q72 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q73 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q70 q71) (Grains.Proof.head _ _ _ _ q72)
   have q74 := Grains.Proof.step _ _ _ q73 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q72)) 33 34 _ 1 _ _ (Grains.Proof.nil q7) rfl
   have q75 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q70 q71) (Grains.Proof.head _ _ _ _ q72) 0 0 _ 1000000 q62 q22 q74 rfl
   have q76 := Grains.Proof.step _ _ _ q70 q71 0 0 _ 64000000 q62 q22 q75 rfl
   have q77 := Grains.Proof.step _ _ _ q69 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048000000 q62 q22 q76 rfl
   have q78 := Grains.Proof.step _ _ _ q68 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536000000 q62 q22 q77 rfl
   have q79 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65536000000 q62 q22 q78 rfl
   let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   have q81 := Grains.Proof.repay 1000000 65536000000 13 q62 q22 (RankCircuits.Cash.Proof.node q80 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q62))
     (Grains.Proof.b_one 1000000 rfl) q79 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q82 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q5 q22) rfl
   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q62) rfl
   let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q22
   let q86 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62
   have q87 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q83 q84 (@RankCircuits.Cash.Proof.aj ℝ q5 q85 q86)
   have q88 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q81 q82 q87
   have q89 := Grains.Proof.step _ _ _ q73 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q72)) 8 34 _ 26 _ _ (Grains.Proof.nil q7) rfl
   have q90 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q70 q71) (Grains.Proof.head _ _ _ _ q72) 0 0 _ 26000000 q46 q22 q89 rfl
   have q91 := Grains.Proof.step _ _ _ q70 q71 0 0 _ 1664000000 q46 q22 q90 rfl
   have q92 := Grains.Proof.step _ _ _ q69 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 53248000000 q46 q22 q91 rfl
   have q93 := Grains.Proof.step _ _ _ q68 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1703936000000 q46 q22 q92 rfl
   have q94 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q67 0 0 _ 1703936000000 q46 q22 q93 rfl
   have q95 := Grains.Proof.repay 1000000 1703936000000 13 q46 q22 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q46) q80)
     (Grains.Proof.b_one 1000000 rfl) q94 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q80)
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q46) rfl
   let q97 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46
   have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q83 (@RankCircuits.Cash.Proof.aj ℝ q5 q97 q85)
   have q99 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q95 q82 q98
   have q100 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q22 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q22
   have q102 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q100 (@RankCircuits.Cash.Proof.aj ℝ q5 q97 q101)
   have q103 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q97 q101) q86
   have q104 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q102 q103
   have q105 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q88 q99 q104
   have q106 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q107 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q105 q106 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q86 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q97 q101 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q97 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q101)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q86))
   have q108 := Grains.Proof.lower _ _ _ q73 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q72))
   have q109 := Grains.Proof.pre_pos _ 34 _ q108 Grains.Proof.eps_pos
   have q110 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q109 rfl
   have q111 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q107 q110 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q86 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q101 _ q80 _
     (@RankCircuits.Cash.Proof.aLeaf ℝ _ q22 _ _ _ rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ q80)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q86))
   have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q113 q114 q24
   have q116 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q117 := @RankCircuits.Cash.Proof.both ℝ _ q50 q35 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q97) q80 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q115 q116 q24
   have q118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q117 q112 q24
   have q120 := fun (q1 : ¬q2 + q3 ≤ q4 ^ 34) => have q40 := (RankCircuits.Cash.Proof.certify _ _ _ _ q39 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ rfl (@RankCircuits.Cash.Proof.negLE ℕ _ _ _ q1)) :);
     have q55 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q40 (RankCircuits.Cash.Proof.certify _ _ _ _ q48 q41) q54 :); have q66 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q55
     (RankCircuits.Cash.Proof.certify _ _ _ _ q64 q65) (@RankCircuits.Cash.Proof.both ℝ _ q52 q32 _ q60 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q52 _) q59 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
     have q119 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q66 q111 q118 :); (RankCircuits.Cash.Proof.hfalse q119 :)
   exact Classical.byContradiction q120)

variable [DecidableEq ι]

set_option maxHeartbeats 4000000 in
/-- A bounded function's average over warmups changes little when
translating by a generator.
Resample one box coordinate and telescope there. -/
theorem shift (f : Multiset ι → ℝ)
    (hf : ∀ s, s.card ≤ P.s.T ^ 40 → |f s| ≤ (P.s.M : ℝ) ^ 24)
    (j : ι) :
    |𝔼 t, (f (w.back t + {j}) - f (w.back t))| ≤ 1 / (P.s.T : ℝ)^6 := by
  rw [expect_prod]
  apply abs_expect_bound; intro m
  rw [expect_update _ j]
  apply abs_expect_bound; intro b
  let s := w.back (m, Function.update b j 0)
  have e (a) : w.back (m, Function.update b j a) = s + a.val • ({j} : Multiset ι) := by
    dsimp [s,back]
    rw [noise_update b j a]; ac_rfl
  simp only [e,add_assoc, ← succ_nsmul]
  have step := expect_delta (width P) (fun n => f (s + n • {j}))
  have fs := w.back_bound (m,Function.update b j 0)
  have bound {n} (h : n ≤ width P) : |f (s + n • {j})| ≤ (P.s.M : ℝ) ^ 24 := by
    apply hf
    rw [Multiset.card_add,Multiset.card_nsmul,Multiset.card_singleton,mul_one]
    change s.card ≤ _ at fs
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.T P.s
     let q3 := q2 ^ 40
     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q5 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
     let q6 : ℝ := Nat.cast q2
     have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q5) rfl
     have q8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q7
     have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 2 q5) rfl
     have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 1 q5) rfl
     have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q8 q9) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q10
     have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 5 5 q5) rfl
     have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
     have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 10 10 q5) rfl
     have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
     have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 20 20 q5) rfl
     have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
     have q18 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 40) q17
     have q19 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q18 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q21 := RankCircuits.Cash.Proof.pre q6 40 RankCircuits.Cash.Proof.eps
     have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
     have q24 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q20 q22 q23
     have q25 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q19 q24
     have q26 := @RankCircuits.Cash.Rules.castNatAdd ℝ q4 (Multiset.card s) n
     have q27 := Eq.trans q26 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q28 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card s)) 1 RankCircuits.Cash.Proof.eps
     let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28
     let q30 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
     have q31 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q30 q29) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps))
     have q32 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q29 q30) q31
     have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q27 q25 q32
     have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 8 8 q5) rfl
     have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q6 4 _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q8 q9) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.preB ℝ _ q6 _ _ _ 4 4 q5) rfl)) q35
     have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 16 1 q5) rfl
     have q38 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q37
     have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 17 17 q5) rfl
     have q40 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q39
     have q41 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 34) q40
     have q42 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (Multiset.card s))
     have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q44 := RankCircuits.Cash.Proof.pre q6 34 RankCircuits.Cash.Proof.eps
     have q45 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
     have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q41 (RankCircuits.Cash.Proof.normNeg _ _ _ q42 q43) q45
     have q47 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Multiset.card s) (q2 ^ 34) fs
     have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q5) rfl
     have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q6 2 _ _ _ q8 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.preB ℝ _ q6 _ _ _ 2 1 q5) rfl)) q49
     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 1 q5) rfl
     have q52 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q51
     have q53 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 7) q52
     have q54 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast n)
     have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q53 (RankCircuits.Cash.Proof.normNeg _ _ _ q54 q55) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q57 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge n (width P) h
     have q59 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q60 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q59
     have q61 := Grains.Proof.lower _ _ _ q60 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q62 := Grains.Proof.lower _ _ _ q61 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q63 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q64 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q65 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q62 q63) (Grains.Proof.head _ _ _ _ q64)
     have q66 := Grains.Proof.step _ _ _ q65 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q64)) 34 40 _ 6 _ _ (Grains.Proof.nil q6) rfl
     have q67 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q62 q63) (Grains.Proof.head _ _ _ _ q64) 0 0 _ 6000000 q44 q21 q66 rfl
     have q68 := Grains.Proof.step _ _ _ q62 q63 0 0 _ 384000000 q44 q21 q67 rfl
     have q69 := Grains.Proof.step _ _ _ q61 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 12288000000 q44 q21 q68 rfl
     have q70 := Grains.Proof.step _ _ _ q60 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 393216000000 q44 q21 q69 rfl
     have q71 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 393216000000 q44 q21 q70 rfl
     let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     have q73 := Grains.Proof.repay 1000000 393216000000 13 q44 q21 (RankCircuits.Cash.Proof.node q72 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q44))
       (Grains.Proof.b_one 1000000 rfl) q71 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q74 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q21) rfl
     have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q44) rfl
     let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q21
     let q78 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44
     have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q76 (@RankCircuits.Cash.Proof.aj ℝ q4 q77 q78)
     have q80 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q73 q74 q79
     have q81 := Grains.Proof.step _ _ _ q65 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q64)) 7 40 _ 33 _ _ (Grains.Proof.nil q6) rfl
     let q82 := RankCircuits.Cash.Proof.pre q6 7 RankCircuits.Cash.Proof.eps
     have q83 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q62 q63) (Grains.Proof.head _ _ _ _ q64) 0 0 _ 33000000 q82 q21 q81 rfl
     have q84 := Grains.Proof.step _ _ _ q62 q63 0 0 _ 2112000000 q82 q21 q83 rfl
     have q85 := Grains.Proof.step _ _ _ q61 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 67584000000 q82 q21 q84 rfl
     have q86 := Grains.Proof.step _ _ _ q60 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 2162688000000 q82 q21 q85 rfl
     have q87 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q59 0 0 _ 2162688000000 q82 q21 q86 rfl
     have q88 := Grains.Proof.repay 1000000 2162688000000 13 q82 q21 (RankCircuits.Cash.Proof.node q72 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q82))
       (Grains.Proof.b_one 1000000 rfl) q87 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q72)
     have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q82) rfl
     let q90 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82
     have q91 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q89 (@RankCircuits.Cash.Proof.aj ℝ q4 q77 q90)
     have q92 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q88 q74 q91
     have q93 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q21 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     let q94 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q21
     have q95 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q93 (@RankCircuits.Cash.Proof.aj ℝ q4 q94 q78)
     have q96 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q94 q78) q90
     have q97 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q80 q92 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q95 q96)
     have q98 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
     have q99 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q97 q98 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q90 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q94 q78 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q94 _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q78)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q90))
     have q100 := Grains.Proof.lower _ _ _ q65 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q64))
     have q101 := Grains.Proof.pre_pos _ 40 _ q100 Grains.Proof.eps_pos
     have q102 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q101 rfl
     have q103 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q72
     have q104 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q21 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q105 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q104 q103
     let q106 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q72
     have q107 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q105 (@RankCircuits.Cash.Proof.aj ℝ q4 q106 q78)
     have q108 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q106 q78) q90
     have q109 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q107 q108
     have q110 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q99 q102 q109
     have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q113 q114 q23
     have q116 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q112 q23
     have q117 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q116 q111 q23
     have q119 := fun (q1 : ¬Multiset.card s + n ≤ q3) => have q34 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 (Multiset.card s + n) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q48 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q33 q34) (RankCircuits.Cash.Proof.certify _ _ _ _ q46 q47) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.both ℝ _ q30 q29 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q30 _) q43 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q58 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q48 (RankCircuits.Cash.Proof.certify _ _ _ _ q56 q57) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) q55
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q118 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q58 q110 q117 :); (RankCircuits.Cash.Proof.hfalse q118 :)
     exact Classical.byContradiction q119)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @IsStrictOrderedRing.toCharZero _ _ _ Real.instIsStrictOrderedRing
   let q3 := 𝔼 i : Fin (width P), (f (s + (i.val + OfNat.ofNat (nat_lit 1)) • {j}) - f (s + i.val • {j}))
   let q4 := |q3|
   let q5 : ℝ := Nat.cast (Scale.T P.s)
   let q6 := q5 ^ 6
   let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q9 := |q3|
   let q10 := 𝔼 i : Fin (width P), (f (s + (i.val + OfNat.ofNat (nat_lit 1)) • {j}) - f (s + i.val • {j}))
   let q11 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q12
   let q14 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
   let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q16 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q10) q13 (@RankCircuits.Cash.Proof.aj ℝ q8 q15 q16)
   have q19 := fun (q7 : q9 = q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q17 q7
   have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q10) q21
   let q23 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q22 q13 (@RankCircuits.Cash.Proof.aj ℝ q8 q23 q16)
   have q26 := fun (q20 : q9 = -q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q24 q20
   have q27 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q3)
   have q29 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q30 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q29
   have q31 := Grains.Proof.lower _ _ _ q30 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q32 := Grains.Proof.lower _ _ _ q31 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q33 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q34 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q35 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q32 q33) (Grains.Proof.head _ _ _ _ q34)
   have q36 := Grains.Proof.lower _ _ _ q35 (@Grains.Proof.head _ q5 1000000 _ (@Grains.Proof.tail _ _ 64 _ q34))
   have q37 := Grains.Proof.pre_pos _ 6 _ q36 Grains.Proof.eps_pos
   let q38 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q38) (@Eq.refl Bool true)
   have q40 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q8) (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q6⁻¹)) q39
   have q41 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 1 q6) q40
   have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q6) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38) q41 q42
   have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q43 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q46 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q38 RankCircuits.Cash.Proof.eps q38 6 (@RankCircuits.Cash.Proof.epsR ℝ q8 q38)
   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 (@Eq.refl Bool true)
   have q48 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q11 RankCircuits.Cash.Proof.eps q11 6 (@RankCircuits.Cash.Proof.epsR ℝ q8 q11)
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 (@Eq.refl Bool true)
   let q50 := RankCircuits.Cash.Proof.pre q5 6 q38
   have q51 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 6 q11))
   have q52 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q49 q51
   have q54 := @RankCircuits.Cash.Proof.epsL ℝ q8 RankCircuits.Cash.Proof.eps
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q54) rfl
   have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) q55
   have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 1 q54) rfl
   have q58 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q56 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q57
   have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 3 3 q54) rfl
   have q60 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q58 q59
   have q61 := RankCircuits.Cash.Proof.preL q5 _ _ _ 6 (@RankCircuits.Cash.Proof.epsL ℝ q8 q38)
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
   let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   have q64 := @RankCircuits.Cash.Proof.ajs ℝ q8 q63 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q65 := Grains.Proof.invert _ _ _ _ _ q60 (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q37 rfl) q62 q64
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q54 rfl
   have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q50) (@Eq.refl Bool true)
   have q68 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q63
   have q69 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q63 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q63 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q63) q66 q67 q68
   have q71 := Grains.Proof.pre_pos _ 7 _ q36 Grains.Proof.eps_pos
   have q72 := @RankCircuits.Cash.Proof.epsL ℝ q8 (RankCircuits.Cash.Proof.pre q5 7 RankCircuits.Cash.Proof.eps)
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q72 rfl
   have q74 := RankCircuits.Cash.Proof.preB q5 _ _ _ 6 7 (@RankCircuits.Cash.Proof.epsR ℝ q8 q11)
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
   let q76 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 7 RankCircuits.Cash.Proof.eps)
   let q77 := RankCircuits.Cash.Proof.pre q5 13 q11
   have q78 := @RankCircuits.Cash.Proof.aj ℝ q8 q76 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77)
   have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q75 q78
   let q81 := f (s + 0 • {j})
   let q82 := |q81|
   let q83 := RankCircuits.Cash.Proof.pre q81 1 RankCircuits.Cash.Proof.eps
   have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q81) q84
   have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q87 := RankCircuits.Cash.Proof.pre q82 1 RankCircuits.Cash.Proof.eps
   let q88 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83
   have q89 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87) q88
   have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q82) (RankCircuits.Cash.Proof.normNeg _ _ _ q85 q86) q89
   have q91 := @And.right (0 ≤ |q81|) (q81 ≤ |q81| ∧ -q81 ≤ |q81| ∧ (|q81| = q81 ∨ |q81| = -q81)) (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q81)
   have q92 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q90 (And.left (And.right q91))
   have q93 := @RankCircuits.Cash.Rules.castNatPow ℝ q8 (Scale.T P.s) 7
   have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 6 1 q54) rfl
   have q95 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q60 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q94
   have q96 := RankCircuits.Cash.Proof.preL q5 _ _ _ 7 (@RankCircuits.Cash.Proof.epsL ℝ q8 q14)
   have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
   have q98 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q93 q95) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q10) q97
   let q99 := RankCircuits.Cash.Proof.pre q5 7 q14
   have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q101 := RankCircuits.Cash.Proof.normNeg (Nat.cast (width P) * q10) _ _ q98 q100
   let q102 := f (s + width P • {j})
   let q103 := RankCircuits.Cash.Proof.pre q102 1 RankCircuits.Cash.Proof.eps
   let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103
   let q105 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q83
   have q106 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q102) q85 (@RankCircuits.Cash.Proof.ajs ℝ q8 q104 q105)
   let q107 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q99
   have q108 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q107 q105) q104
   have q109 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q105 q107) q108
   have q110 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q106 q101 q109
   have q111 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q110 step
   have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q103) (@Eq.refl Bool true)
   have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q99) (@Eq.refl Bool true)
   have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q83) (@Eq.refl Bool true)
   let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q99
   have q116 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@RankCircuits.Cash.Proof.aj ℝ q8 q115 q88)
   let q117 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q103
   have q118 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q115 q88) q117
   have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q116 q112 q118
   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q103) rfl
   have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q99) rfl
   have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q83) rfl
   have q123 := @RankCircuits.Cash.Proof.mulL ℝ _ q115 q88 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q107 q105 (RankCircuits.Cash.Proof.node q107 q105) q121 q122 (@RankCircuits.Cash.Proof.aj ℝ q8 q107 q105)
   have q124 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q123 q120 q108
   have q125 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q111 q119) q124
   have q126 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q92 q125 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q104 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q88 q107 q105 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q107) q84
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q104))
   have q127 := RankCircuits.Cash.Proof.preR q5 _ _ _ 7 (@RankCircuits.Cash.Proof.epsR ℝ q8 q14)
   have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
   have q129 := RankCircuits.Cash.Proof.preR q5 _ _ _ 7 (@RankCircuits.Cash.Proof.epsR ℝ q8 q11)
   have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q129 rfl
   let q131 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 7 q11)
   have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q130 (@RankCircuits.Cash.Proof.aj ℝ q8 q115 q131)
   let q134 : ℝ := Nat.cast P.s.M
   have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q134 _ _ _ 2 1 q54) rfl
   have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q134 _ _ _ 1 1 q54) rfl
   have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q134 _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q134)) q136
   have q138 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q137 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q134) q135
   have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q134 _ _ _ 3 3 q54) rfl
   have q140 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q138 q139
   have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q134 _ _ _ 6 6 q54) rfl
   have q142 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q140 q141
   have q143 := RankCircuits.Cash.Proof.preB q134 _ _ _ 12 12 q54
   have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
   have q145 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q142 q144
   have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q147 := @RankCircuits.Cash.Proof.normNeg ℝ _ q82 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q87) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q82) q146
   let q148 := RankCircuits.Cash.Proof.pre q134 24 RankCircuits.Cash.Proof.eps
   let q149 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q148
   have q150 := @RankCircuits.Cash.Proof.aj ℝ q8 q149 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q87)
   have q151 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q145 q147 q150
   have q152 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q151 (bound (Nat.zero_le (width P)))
   let q154 := RankCircuits.Cash.Proof.pre q5 6 RankCircuits.Cash.Proof.eps
   have q155 := RankCircuits.Cash.Proof.preL q134 _ _ _ 24 (@RankCircuits.Cash.Proof.epsL ℝ q8 q154)
   have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
   have q157 := RankCircuits.Cash.Proof.preR q5 _ _ _ 6 (@RankCircuits.Cash.Proof.epsR ℝ q8 q103)
   have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 rfl
   have q159 := RankCircuits.Cash.Proof.preB q5 _ _ _ 7 6 (@RankCircuits.Cash.Proof.epsR ℝ q8 q11)
   have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q159 rfl
   let q161 := RankCircuits.Cash.Proof.pre q5 6 q103
   let q162 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q161
   let q163 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77
   have q164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q158 q160 (@RankCircuits.Cash.Proof.aj ℝ q8 q162 q163)
   let q165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q134 24 q154)
   have q166 := @RankCircuits.Cash.Proof.aj ℝ q8 q165 (RankCircuits.Cash.Proof.node q162 q163)
   have q167 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q156 q164 q166
   have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 6 1 q54) rfl
   have q171 := RankCircuits.Cash.Proof.preR q134 _ _ _ 24 (@RankCircuits.Cash.Proof.epsR ℝ q8 q154)
   have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q171 rfl
   have q173 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q172 q170 (@RankCircuits.Cash.Proof.aj ℝ q8 q165 q76)
   have q174 := @RankCircuits.Cash.Proof.preL ℝ _ q5 RankCircuits.Cash.Proof.eps q103 q103 6 (@RankCircuits.Cash.Proof.epsL ℝ q8 q103)
   have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q174 (@Eq.refl Bool true)
   let q176 := RankCircuits.Cash.Proof.node q165 q76
   have q177 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q173 q175 (@RankCircuits.Cash.Proof.aj ℝ q8 q176 q162)
   have q179 := @And.right (0 ≤ |q102|) (q102 ≤ |q102| ∧ -q102 ≤ |q102| ∧ (|q102| = q102 ∨ |q102| = -q102)) (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q102)
   have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q181 := @RankCircuits.Cash.Proof.normNeg ℝ _ q102 q104 q117 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q102) q180
   let q182 := |q102|
   let q183 := RankCircuits.Cash.Proof.pre q182 1 RankCircuits.Cash.Proof.eps
   let q184 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q183
   have q185 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q182) q181 (@RankCircuits.Cash.Proof.aj ℝ q8 q184 q117)
   have q186 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q185 (And.left q179)
   have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q183 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q188 := @RankCircuits.Cash.Proof.normNeg ℝ _ q182 q184 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q183) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q182) q187
   have q189 := @RankCircuits.Cash.Proof.aj ℝ q8 q149 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q183)
   have q190 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q145 q188 q189
   have q191 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q190 (bound (@le_rfl ℕ Nat.instPreorder (width P)))
   have q192 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q186 q191 (@RankCircuits.Cash.Proof.left0 ℝ _ q184 q117 _ q149 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q149 _ q184 _ q149 q187 (@RankCircuits.Cash.Proof.azr ℝ _ q149))
     (@RankCircuits.Cash.Proof.aj ℝ _ q149 q117))
   have q193 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q148 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q194 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q148
   let q195 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   let q196 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q195
   have q197 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q193 (@RankCircuits.Cash.Proof.aj ℝ q8 q194 q196)
   have q198 := @RankCircuits.Cash.Proof.azr ℝ q8 (RankCircuits.Cash.Proof.node q194 q196)
   have q199 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q197 q180 q198
   have q201 := Grains.Proof.step _ _ _ q35 (@Grains.Proof.head q134 q5 1000000 _ (@Grains.Proof.tail _ q134 64 _ q34)) 0 1 _ 1 _ _ (Grains.Proof.nil q5) rfl
   have q202 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q32 q33) (Grains.Proof.head _ _ _ _ q34) 24 0 _ 999976 RankCircuits.Cash.Proof.eps q195 q201 rfl
   have q203 := Grains.Proof.step _ _ _ q32 q33 0 0 _ 63998464 q148 q195 q202 rfl
   have q204 := Grains.Proof.step _ _ _ q31 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047950848 q148 q195 q203 rfl
   have q205 := Grains.Proof.step _ _ _ q30 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65534427136 q148 q195 q204 rfl
   have q206 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q29 0 0 _ 65534427136 q148 q195 q205 rfl
   let q207 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q195
   have q208 := Grains.Proof.repay 1000000 65534427136 13 q148 q195 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q148) q207)
     (Grains.Proof.b_one 1000000 rfl) q206 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q209 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q148) rfl
   have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q195) rfl
   let q212 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q148
   have q213 := @RankCircuits.Cash.Proof.aj ℝ q8 q212 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q195)
   have q214 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q211 q213
   have q215 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q208 q209 q214
   have q216 := Grains.Proof.pre_pos _ 1 _ q36 Grains.Proof.eps_pos
   have q217 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q216 rfl
   have q218 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q195 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q219 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q218 (@RankCircuits.Cash.Proof.aj ℝ q8 q212 q207)
   have q220 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q215 q217 q219
   have q221 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q148 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q223 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
   have q224 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q221 q222 q223
   have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q229 := @RankCircuits.Cash.Proof.normNeg ℝ _ (-q102) q117 q104 q181 q228
   have q230 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q182) q229 (@RankCircuits.Cash.Proof.aj ℝ q8 q184 q104)
   have q231 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q230 (And.left (And.right q179))
   have q232 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q231 q191 (@RankCircuits.Cash.Proof.left0 ℝ _ q184 q104 _ q149 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q149 _ q184 _ q149 q187 (@RankCircuits.Cash.Proof.azr ℝ _ q149))
     (@RankCircuits.Cash.Proof.aj ℝ _ q149 q104))
   have q233 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q82 q81 _ q105 _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q82) q85 (@RankCircuits.Cash.Proof.aj ℝ _ _ q105))
     (And.left q91)
   have q234 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q233 (RankCircuits.Cash.Proof.heqMul _ _ _ q111 q119) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q117 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q105 q115 q88 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q115) q86 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q117))
   have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q14) rfl
   have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q11) rfl
   have q237 := @RankCircuits.Cash.Proof.aj ℝ q8 q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
   have q238 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q235 q236 q237
   have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q127 rfl
   have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q129 rfl
   have q241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q239 q240 (@RankCircuits.Cash.Proof.aj ℝ q8 q107 q131)
   have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q157 rfl
   let q246 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q161
   have q247 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q160 (@RankCircuits.Cash.Proof.aj ℝ q8 q246 q163)
   have q248 := @RankCircuits.Cash.Proof.aj ℝ q8 q165 (RankCircuits.Cash.Proof.node q246 q163)
   have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q156 q247 q248
   have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q174 rfl
   have q253 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.node q149 q196) q117 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q154) q176 q246 (RankCircuits.Cash.Proof.node q176 q246) q173 q252
     (@RankCircuits.Cash.Proof.aj ℝ q8 q176 q246)
   have q259 := fun (q1 : ¬q4 ≤ 1 / q6) => have q45 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q44 (@RankCircuits.Cash.Proof.negLE ℝ _ q4 _ q1) :); have q53 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q45
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q37 rfl) q52 :); have q70 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q53 (RankCircuits.Cash.Proof.heqMul _ _ _ q65 q69) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ q63 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q50 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q80 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q70 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q71 rfl) q79 :); have q226 := (fun (q28 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
     (RankCircuits.Cash.Proof.node q15 q16)) => have q133 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q126 (RankCircuits.Cash.Proof.heqMul _ _ _ q28 q132)
     (@RankCircuits.Cash.Proof.both ℝ _ _ q104 q115 q131 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q107 q115 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q99 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ q104 q131) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q153 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q133 q152 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q149 _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q149 _ _ _ q149 q146 (@RankCircuits.Cash.Proof.azr ℝ _ q149)) (@RankCircuits.Cash.Proof.aj ℝ _ q149 _)) :); have q168 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q153
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q37 rfl) q167 :); have q169 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q80 q168 (@RankCircuits.Cash.Proof.both ℝ _ q76 _ q165 _ _ q162 _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q76 q165) (@RankCircuits.Cash.Proof.right1 ℝ _ q162 q163 _ _ q162 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q77 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q162))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q162)) :); have q178 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q37 rfl) q169 q177 :);
     have q200 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q178 q192 q199 :); have q225 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q200 q220 q224 :);
     (RankCircuits.Cash.Proof.hfalse q225 :) :); have q257 := (fun (q227 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q23 q16)) => have q242 := (RankCircuits.Cash.Proof.heqMul _ _ _
     (RankCircuits.Cash.Proof.heqMul _ _ _ q227 q238) q241 :); have q243 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q234 q242 (@RankCircuits.Cash.Proof.both ℝ _ _ q117 q107 q131 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ q115 q107 _ _ q100 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q117 q131) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q244 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q243 q152 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q149 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q149 _ _ _ q149 q146
     (@RankCircuits.Cash.Proof.azr ℝ _ q149)) (@RankCircuits.Cash.Proof.aj ℝ _ q149 _)) :); have q250 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q244 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q37 rfl) q249 :);
     have q251 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q80 q250 (@RankCircuits.Cash.Proof.both ℝ _ q76 _ q165 _ q176 q246 _ (@RankCircuits.Cash.Proof.ajs ℝ _ q76 q165)
     (@RankCircuits.Cash.Proof.right1 ℝ _ q246 q163 _ _ q246 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q77 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q246)) (@RankCircuits.Cash.Proof.aj ℝ _ q176 q246)) :);
     have q254 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q37 rfl) q251 q253 :); have q255 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q232 q254
     (@RankCircuits.Cash.Proof.both ℝ _ q149 q104 _ q117 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q149 q196 q149 q194 _ q193 (@RankCircuits.Cash.Proof.aj ℝ q8 q194 q196)) q180 q198) :);
     have q256 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q255 q220 q224 :); (RankCircuits.Cash.Proof.hfalse q256 :) :);
     (Or.elim (Or.imp q19 q26 (And.right (And.right q27))) q226 q257 :)
   exact Classical.byContradiction q259)

/-- Average marginal cost. -/
def marg (s : Multiset ι) : ℝ :=
  𝔼 t, (w.cost (w.back t + s) - w.cost (w.back t))

theorem marg_zero : w.marg 0 = 0 := by simp [marg]

/-- Adding one generator to short bag: apply shift repeatedly on generator cost increment. -/
theorem step (i : ι) {s : Multiset ι} (h : s.card ≤ 2 * P.s.T) :
    |w.marg (s + {i}) - w.marg s - w.marg {i}| ≤ s.card / (P.s.T : ℝ)^6 := by
  induction s using Multiset.induction with
  | empty => simp [w.marg_zero]
  | cons j s ih =>
    rw [Multiset.card_cons] at h ⊢
    have add (r : Multiset ι) :
        w.marg (r + {i}) - w.marg r =
          𝔼 t, (w.cost (w.back t + r + {i}) - w.cost (w.back t + r)) := by
      simp [marg, Finset.expect_sub_distrib, add_assoc]
    have hstep :
        |(w.marg (j ::ₘ s + {i}) - w.marg (j ::ₘ s)) -
          (w.marg (s + {i}) - w.marg s)| ≤ 1 / (P.s.T : ℝ)^6 := by
      rw [add,add, ← Finset.expect_sub_distrib, ← Multiset.singleton_add]
      simp only [← add_assoc]
      apply w.shift (fun r => w.cost (r + s + {i}) - w.cost (r + s))
      intro r hr
      apply w.lip
      rw [Multiset.card_add]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := Multiset.card s
       let q3 := Scale.T P.s
       let q4 := q3 ^ 60
       let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q6 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
       let q7 : ℝ := Nat.cast q3
       have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
       have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
       have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q6) rfl
       have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q10
       have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q6) rfl
       have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
       have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 1 q6) rfl
       have q15 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q14
       have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 7 7 q6) rfl
       have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
       have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 14 1 q6) rfl
       have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q18
       have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 15 15 q6) rfl
       have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
       have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 30 30 q6) rfl
       have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
       have q24 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 60) q23
       have q25 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q24 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q27 := RankCircuits.Cash.Proof.pre q7 60 RankCircuits.Cash.Proof.eps
       have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q29 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
       have q30 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q28 q29
       have q31 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q4) RankCircuits.Cash.Proof.eps) _ _ q25 q30
       have q32 := @RankCircuits.Cash.Rules.castNatAdd ℝ q5 (Multiset.card r) q2
       have q33 := Eq.trans q32 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       let q34 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card r)) 1 RankCircuits.Cash.Proof.eps
       let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34
       let q36 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27
       let q37 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q36
       let q38 : ℝ := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps)
       have q39 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q37 q35) q38
       have q40 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q35 q37) q39
       have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q33 q31 q40
       have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 1 q6) rfl
       have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q7 2 _ _ q9 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q7 _ _ _ 2 2 q6) rfl))
         (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q43
       have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 5 5 q6) rfl
       have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q45
       have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 10 10 q6) rfl
       have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q47
       have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 20 20 q6) rfl
       have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q49
       have q51 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 40) q50
       have q52 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast (Multiset.card r))
       have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q54 := RankCircuits.Cash.Proof.pre q7 40 RankCircuits.Cash.Proof.eps
       let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54
       have q56 := @RankCircuits.Cash.Proof.aj ℝ q5 q55 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
       have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q51 (RankCircuits.Cash.Proof.normNeg _ _ _ q52 q53) q56
       have q58 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Multiset.card r) (q3 ^ 40) hr
       have q59 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q55
       let q60 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q55
       have q61 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q59 (@RankCircuits.Cash.Proof.aj ℝ q5 q60 q36)
       let q62 := RankCircuits.Cash.Proof.node q60 q36
       have q63 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q61 q53 (@RankCircuits.Cash.Proof.azr ℝ q5 q62)
       have q64 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.aj ℝ q5 q62 q38)
       let q66 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
       have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q66) rfl
       have q68 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q67
       have q69 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q5 2 q3) q68
       have q70 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q5 q2 1) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ q38 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNat ℝ _ 1)
         (@RankCircuits.Cash.Proof.ajs ℝ _ q38 _))
       have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q72 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q71 q29
       have q73 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q69 (RankCircuits.Cash.Proof.normNeg _ _ _ q70 q72) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q74 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (q2 + 1) (2 * q3) h
       have q75 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
       have q76 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q55
       let q77 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q55
       have q78 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q55 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
         ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q77 q75 q76
       have q79 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.aj ℝ q5 q77 q36)
       have q80 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q77 q36) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q66)
       have q81 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q79 q80) q71 (@RankCircuits.Cash.Proof.azr ℝ _ _)
       have q83 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
       have q84 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q83
       have q85 := Grains.Proof.lower _ _ _ q84 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
       have q86 := Grains.Proof.lower _ _ _ q85 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q87 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q88 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q89 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q86 q87) (Grains.Proof.head _ _ _ _ q88)
       have q90 := Grains.Proof.step _ _ _ q89 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q88)) 40 60 _ 20 _ _ (Grains.Proof.nil q7) rfl
       have q91 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q86 q87) (Grains.Proof.head _ _ _ _ q88) 0 0 _ 20000000 q54 q27 q90 rfl
       have q92 := Grains.Proof.step _ _ _ q86 q87 0 0 _ 1280000000 q54 q27 q91 rfl
       have q93 := Grains.Proof.step _ _ _ q85 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 40960000000 q54 q27 q92 rfl
       have q94 := Grains.Proof.step _ _ _ q84 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1310720000000 q54 q27 q93 rfl
       have q95 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 1310720000000 q54 q27 q94 rfl
       let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
       have q97 := Grains.Proof.repay 1000000 1310720000000 13 q54 q27 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q54) q96)
         (Grains.Proof.b_one 1000000 rfl) q95 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q98 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q54) rfl
       have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q27) rfl
       let q101 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54
       have q102 := @RankCircuits.Cash.Proof.aj ℝ q5 q101 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q27)
       have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q99 q100 q102
       have q104 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q97 q98 q103
       have q105 := Grains.Proof.step _ _ _ q89 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q88)) 1 60 _ 59 _ _ (Grains.Proof.nil q7) rfl
       have q106 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q86 q87) (Grains.Proof.head _ _ _ _ q88) 0 0 _ 59000000 q66 q27 q105 rfl
       have q107 := Grains.Proof.step _ _ _ q86 q87 0 0 _ 3776000000 q66 q27 q106 rfl
       have q108 := Grains.Proof.step _ _ _ q85 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 120832000000 q66 q27 q107 rfl
       have q109 := Grains.Proof.step _ _ _ q84 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3866624000000 q66 q27 q108 rfl
       have q110 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q83 0 0 _ 3866624000000 q66 q27 q109 rfl
       have q111 := Grains.Proof.repay 1000000 3866624000000 13 q66 q27 (RankCircuits.Cash.Proof.node q96 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q66))
         (Grains.Proof.b_one 1000000 rfl) q110 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q96)
       have q112 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q27) rfl
       have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q66) rfl
       let q115 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q66
       have q116 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q27) q115
       have q117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q113 q114 q116
       have q118 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q111 q112 q117
       have q119 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q27 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       let q120 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q27
       have q121 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q119 (@RankCircuits.Cash.Proof.aj ℝ q5 q101 q120)
       have q122 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q101 q120) q115
       have q123 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q121 q122
       have q124 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q104 q118 q123
       have q125 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
       have q126 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q124 q125 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q115 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q101 q120 _ _ _
         (@RankCircuits.Cash.Proof.ajs ℝ _ q101 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q120)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q115))
       have q127 := Grains.Proof.lower _ _ _ q89 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q88))
       have q128 := Grains.Proof.pre_pos _ 60 _ q127 Grains.Proof.eps_pos
       have q129 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q128 rfl
       have q130 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q126 q129 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q115 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q120 _ q96 _
         (@RankCircuits.Cash.Proof.aLeaf ℝ _ q27 _ _ _ rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ q96)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q115))
       have q131 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q66 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q132 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q134 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q132 q133 q29
       have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q136 := @RankCircuits.Cash.Proof.both ℝ _ q77 q36 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q101) q96 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q134 q135 q29
       have q137 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q136 q131 q29
       have q139 := fun (q1 : ¬Multiset.card r + q2 ≤ q4) => have q42 := (@RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) q4 (Multiset.card r + q2) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
         have q65 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q42) (RankCircuits.Cash.Proof.certify _ _ _ _ q57 q58) q64 :);
         have q82 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q65 (RankCircuits.Cash.Proof.certify _ _ _ _ q73 q74) q81 :);
         have q138 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q82 q130 q137 :); (RankCircuits.Cash.Proof.hfalse q138 :)
       exact Classical.byContradiction q139)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := marg w (j ::ₘ s + {i})
     let q3 := marg w (j ::ₘ s)
     let q4 := q2 - q3
     let q5 := marg w {i}
     let q6 := q4 - q5
     let q7 := |q6|
     let q8 := Multiset.card s
     let q9 : ℝ := Nat.cast (Scale.T P.s)
     let q10 := q9 ^ 6
     let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q13 := |q6|
     let q14 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q3) q15
     let q17 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17
     let q19 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
     have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q16 (@RankCircuits.Cash.Proof.aj ℝ q12 q18 q19)
     let q21 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
     have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q5) q22
     let q24 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21
     have q25 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q18 q19) q24
     have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q20 q23 q25
     let q27 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
     have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q7) q28
     let q30 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27
     let q31 := RankCircuits.Cash.Proof.node q19 q30
     have q32 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q12 q19 q30) (@RankCircuits.Cash.Proof.aj ℝ q12 q18 q31)
     let q33 := RankCircuits.Cash.Proof.node q18 q31
     have q34 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q32 (@RankCircuits.Cash.Proof.aj ℝ q12 q33 q24)
     have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q26 q29 q34
     have q37 := fun (q11 : q13 = q6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q35 q11
     have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q40 := @RankCircuits.Cash.Proof.azl ℝ q12 RankCircuits.Cash.Proof.z
     have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q43 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q41 q42 q40
     have q44 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q43 q39 q40
     have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q26 q44) q29 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q30 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q30 _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q30) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q47 := fun (q38 : q13 = -q6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q45 q38
     have q48 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q12 q6)
     let q50 := marg w (s + {i})
     have q51 := @RankCircuits.Cash.Proof.normAtom ℝ q12 (marg w s)
     let q52 := RankCircuits.Cash.Proof.pre (marg w s) 1 RankCircuits.Cash.Proof.eps
     have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q54 := RankCircuits.Cash.Proof.pre q50 1 RankCircuits.Cash.Proof.eps
     let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54
     let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
     have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q50) (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q53) (@RankCircuits.Cash.Proof.ajs ℝ q12 q55 q56)
     have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
     let q61 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54
     have q62 := @RankCircuits.Cash.Proof.both ℝ _ q56 q55 q60 q61 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q58 q59 q40
     have q63 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q20 (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q62) (@RankCircuits.Cash.Proof.right0 ℝ _ q60 q61 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q18 q19 q60 _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q19 q60) (@RankCircuits.Cash.Proof.aj ℝ _ q18 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q61))
     have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q65 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.both ℝ _ q19 q60 _ q56 _ _ _ q42 q53 q40) q40
     have q66 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 q64 q40
     let q67 := q50 - marg w s
     let q68 := q4 - q67
     let q69 := |q68|
     let q70 := RankCircuits.Cash.Proof.pre q69 1 RankCircuits.Cash.Proof.eps
     let q71 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q70
     let q72 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
     let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     have q74 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q72 (RankCircuits.Cash.Proof.node q73 q56)) (RankCircuits.Cash.Proof.node q55 q71)
     have q75 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q71 q55) q74
     have q76 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q69) (RankCircuits.Cash.Proof.normNeg _ _ _ q63 q66) q75
     have q77 := @And.right (0 ≤ |q68|) (q68 ≤ |q68| ∧ -q68 ≤ |q68| ∧ (|q68| = q68 ∨ |q68| = -q68)) (@RankCircuits.Cash.Rules.abs_rule ℝ q12 q68)
     have q78 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q76 (And.left q77)
     have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q80 := RankCircuits.Cash.Proof.node q56 q30
     have q81 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.aj ℝ q12 q56 q30) (@RankCircuits.Cash.Proof.azl ℝ q12 q80)
     have q82 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q79 q81 (@RankCircuits.Cash.Proof.azl ℝ q12 q80)
     let q83 := RankCircuits.Cash.Proof.node q24 q55
     have q84 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q55 q24) (@RankCircuits.Cash.Proof.aj ℝ q12 q83 q71)
     have q85 := @RankCircuits.Cash.Proof.aj ℝ q12 q80 (RankCircuits.Cash.Proof.node q83 q71)
     have q86 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q82 q84 q85
     have q88 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q89 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q88
     have q90 := Grains.Proof.lower _ _ _ q89 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q91 := Grains.Proof.lower _ _ _ q90 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q92 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q93 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q94 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q91 q92) (Grains.Proof.head _ _ _ _ q93)
     have q95 := Grains.Proof.lower _ _ _ q94 (@Grains.Proof.head _ q9 1000000 _ (@Grains.Proof.tail _ _ 64 _ q93))
     have q96 := Grains.Proof.pre_pos _ 6 _ q95 Grains.Proof.eps_pos
     have q97 := RankCircuits.Cash.Proof.preR q9 _ _ _ 6 (@RankCircuits.Cash.Proof.epsR ℝ q12 q52)
     have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q97 rfl
     have q99 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q27 RankCircuits.Cash.Proof.eps q27 6 (@RankCircuits.Cash.Proof.epsR ℝ q12 q27)
     have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q99 (@Eq.refl Bool true)
     let q101 := RankCircuits.Cash.Proof.pre q9 6 q52
     let q102 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q101
     let q103 := RankCircuits.Cash.Proof.pre q9 6 q27
     have q104 := @RankCircuits.Cash.Proof.ajs ℝ q12 q102 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q103)
     have q105 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q98 q100 q104
     have q106 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q21 RankCircuits.Cash.Proof.eps q21 6 (@RankCircuits.Cash.Proof.epsR ℝ q12 q21)
     have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q106 (@Eq.refl Bool true)
     have q108 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q54 RankCircuits.Cash.Proof.eps q54 6 (@RankCircuits.Cash.Proof.epsR ℝ q12 q54)
     have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 (@Eq.refl Bool true)
     let q110 := RankCircuits.Cash.Proof.pre q9 6 q21
     let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q110
     let q112 := RankCircuits.Cash.Proof.pre q9 6 q54
     let q113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q112
     have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q109 (@RankCircuits.Cash.Proof.ajs ℝ q12 q111 q113)
     have q115 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q70 RankCircuits.Cash.Proof.eps q70 6 (@RankCircuits.Cash.Proof.epsR ℝ q12 q70)
     have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 (@Eq.refl Bool true)
     let q117 := RankCircuits.Cash.Proof.node q113 q111
     let q118 := RankCircuits.Cash.Proof.pre q9 6 q70
     have q119 := @RankCircuits.Cash.Proof.ajs ℝ q12 q117 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q118)
     have q120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q114 q116 q119
     have q121 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q120 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q123 := RankCircuits.Cash.Proof.pre q10⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q123) (@Eq.refl Bool true)
     have q125 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q12) (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q10⁻¹)) q124
     have q126 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q12 1 q10) q125
     have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q128 := @RankCircuits.Cash.Proof.normNeg ℝ _ q69 q71 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q69) q127
     have q129 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q123) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70)
     have q130 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q126 q128 q129
     have q131 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q130 hstep
     have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q115 rfl
     have q133 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q123 RankCircuits.Cash.Proof.eps q123 6 (@RankCircuits.Cash.Proof.epsR ℝ q12 q123)
     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q133 (@Eq.refl Bool true)
     let q135 := RankCircuits.Cash.Proof.pre q9 6 q123
     let q136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q135
     have q137 := @RankCircuits.Cash.Proof.aj ℝ q12 q136 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q118)
     have q138 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q134 q132 q137
     have q139 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q131 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q96 rfl) q138
     have q140 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
     have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 1 q140) rfl
     have q142 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q9 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q9)) q141
     have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 1 q140) rfl
     have q144 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q142 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q9) q143
     have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 3 3 q140) rfl
     have q146 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q144 q145
     have q147 := RankCircuits.Cash.Proof.preL q9 _ _ _ 6 (@RankCircuits.Cash.Proof.epsL ℝ q12 q123)
     have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
     have q149 := @RankCircuits.Cash.Proof.ajs ℝ q12 q136 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q150 := Grains.Proof.invert q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 6 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q123) q136 (RankCircuits.Cash.Proof.node
       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q136) q146 (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q10⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q96 rfl) q148 q149
     have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q140 rfl
     have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q135) (@Eq.refl Bool true)
     let q153 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q135
     have q154 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q153
     have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q151 q152 q154
     have q156 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q139 (RankCircuits.Cash.Proof.heqMul _ _ _ q150 q155) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q153 _ _ _
       (@RankCircuits.Cash.Proof.left0 ℝ _ q136 _ q153 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q135 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q158 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q67 q5 _ q24 _ q57 q23 (@RankCircuits.Cash.Proof.left1 ℝ _ q56 q55 q24 q83 _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q55 q24)
       (@RankCircuits.Cash.Proof.aj ℝ _ q56 q83))) (@RankCircuits.Cash.Proof.both ℝ _ q56 q83 q60 _ _ _ _ q58 (@RankCircuits.Cash.Proof.both ℝ _ q24 q55 _ q61 _ _ _ q39 q59 q40) q40)
     let q159 := q67 - q5
     let q160 := |q159|
     let q161 := RankCircuits.Cash.Proof.pre q160 1 RankCircuits.Cash.Proof.eps
     let q162 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q161
     let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     let q164 := RankCircuits.Cash.Proof.node q163 q61
     have q165 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q60 q162) q164
     have q166 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q162 q60) q165
     have q167 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q160) q158 q166
     have q168 := @And.right (0 ≤ |q159|) (q159 ≤ |q159| ∧ -q159 ≤ |q159| ∧ (|q159| = q159 ∨ |q159| = -q159)) (@RankCircuits.Cash.Rules.abs_rule ℝ q12 q159)
     have q169 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q167 (And.left q168)
     have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
     have q171 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q161 RankCircuits.Cash.Proof.eps q161 6 (@RankCircuits.Cash.Proof.epsR ℝ q12 q161)
     have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q171 (@Eq.refl Bool true)
     let q173 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101
     let q174 := RankCircuits.Cash.Proof.pre q9 6 q161
     let q175 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q174
     have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q172 (@RankCircuits.Cash.Proof.aj ℝ q12 q173 q175)
     have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
     have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q108 rfl
     let q179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q110
     let q180 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q112
     have q181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q178 (@RankCircuits.Cash.Proof.ajs ℝ q12 q179 q180)
     let q182 := RankCircuits.Cash.Proof.node q180 q179
     have q183 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q173 q175) q182
     have q184 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q176 q181 q183
     have q185 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q169 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q96 rfl) q184
     have q186 := @RankCircuits.Cash.Rules.div_rule ℝ q12 (Nat.cast q8) q10
     let q187 : ℝ := Nat.cast q8
     have q188 := RankCircuits.Cash.Proof.preL q187 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q123)
     have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 (@Eq.refl Bool true)
     have q190 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q187) (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q10⁻¹)) q189
     have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q161 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q192 := @RankCircuits.Cash.Proof.normNeg ℝ _ q160 q162 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q161) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q160) q191
     let q193 := RankCircuits.Cash.Proof.pre q187 1 q123
     have q194 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q193) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q161)
     have q195 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q186 q190) q192 q194
     have q197 := fun (q196 : ¬q8 ≤ 2 * Scale.T P.s) => (by omega : False)
     have q198 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q195 (ih (Decidable.byContradiction q197))
     have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q171 rfl
     have q200 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q193 RankCircuits.Cash.Proof.eps q193 6 (@RankCircuits.Cash.Proof.epsR ℝ q12 q193)
     have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q200 (@Eq.refl Bool true)
     let q202 := RankCircuits.Cash.Proof.pre q9 6 q193
     let q203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q202
     have q204 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174) q203
     have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q199 q201 q204
     have q206 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q198 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q96 rfl) q205
     let q207 := RankCircuits.Cash.Proof.pre q187 1 RankCircuits.Cash.Proof.eps
     have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q207) rfl
     have q209 := RankCircuits.Cash.Proof.preR q187 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q123)
     have q210 := @RankCircuits.Cash.Proof.preL ℝ _ q9 q123 q207 q193 6 q209
     have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q210 (@Eq.refl Bool true)
     let q212 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q202
     have q213 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q207) q212
     have q214 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q211 q213
     have q215 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q206 (RankCircuits.Cash.Proof.heqMul _ _ _ q150 q214) (@RankCircuits.Cash.Proof.both ℝ _ _ q203 _ q212 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q202 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     have q216 := @RankCircuits.Cash.Rules.div_rule ℝ q12 (Nat.cast (q8 + 1)) q10
     have q217 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatAdd ℝ _ q8 _) (@RankCircuits.Cash.Proof.normAdd ℝ _ q187 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q187)
       (@RankCircuits.Cash.Proof.normNat ℝ _ 1) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))) (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q10⁻¹)) (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q124 q189 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q219 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q193 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q220 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q123) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q193) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q123) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q193) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q218 q219 q40
     have q221 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q216 q217) q220
     have q222 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q7) q221 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
     have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q133 rfl
     have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q200 rfl
     have q227 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q123) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q193) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
       (RankCircuits.Cash.Proof.pre q9 6 RankCircuits.Cash.Proof.eps)) q153 q212 (RankCircuits.Cash.Proof.node q153 q212) q225 q226 (@RankCircuits.Cash.Proof.aj ℝ q12 q153 q212)
     let q228 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103
     have q229 := @RankCircuits.Cash.Proof.aj ℝ q12 q228 (RankCircuits.Cash.Proof.node q153 q212)
     have q230 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q224 q227 q229
     have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q140 rfl
     have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q207) rfl
     have q234 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q232 q233 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q135) rfl
     have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q210 rfl
     have q237 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q207) q136 q136 q203 (RankCircuits.Cash.Proof.node q136 q203) q235 q236
       (@RankCircuits.Cash.Proof.aj ℝ q12 q136 q203)
     have q238 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q207)) (RankCircuits.Cash.Proof.node q136 q203)
     have q239 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q234 q237 q238
     have q242 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q243 := @RankCircuits.Cash.Proof.left1 ℝ _ q173 q175 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174) RankCircuits.Cash.Proof.z q173 q242 (@RankCircuits.Cash.Proof.azr ℝ q12 q173)
     have q244 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q243 (@RankCircuits.Cash.Proof.aj ℝ q12 q228 q173)
     let q245 := RankCircuits.Cash.Proof.node q228 q173
     have q246 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q245
     have q247 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q244 q246
     have q248 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q245) q182
     have q249 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q247 q248
     have q251 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q253 := @RankCircuits.Cash.Proof.both ℝ _ q113 q111 q180 q179 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q251 q252 q40
     have q254 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q257 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q103) q102 q228 q173 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q255 q256 q40
     have q258 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q254 q257 q40
     have q259 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q258 q253 q40
     let q263 := RankCircuits.Cash.Proof.node q73 q30
     let q264 := RankCircuits.Cash.Proof.node q72 q263
     have q265 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q160) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ q158 (@RankCircuits.Cash.Proof.both ℝ _ q60 q164 q56 q83 _ _ _ q53
       (@RankCircuits.Cash.Proof.both ℝ _ q163 q61 q24 q55 _ _ _ q22 q64 q40) q40)) (@RankCircuits.Cash.Proof.right0 ℝ _ q56 q83 q162 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q162 q56) (@RankCircuits.Cash.Proof.aj ℝ _ _ q83))
     have q266 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q265 (And.left (And.right q168))
     have q267 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q266 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q96 rfl) (@RankCircuits.Cash.Proof.mulL ℝ _ _ q83 _ _ q117 _ (@RankCircuits.Cash.Proof.mulL ℝ _ q56 q162 _ q102 q175 _ q98 q172
       (@RankCircuits.Cash.Proof.aj ℝ _ q102 q175)) q114 (@RankCircuits.Cash.Proof.aj ℝ _ _ q117))
     have q268 := @RankCircuits.Cash.Proof.left1 ℝ _ q102 q175 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174) RankCircuits.Cash.Proof.z q102 q242 (@RankCircuits.Cash.Proof.azr ℝ q12 q102)
     have q269 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q268 (@RankCircuits.Cash.Proof.aj ℝ q12 q228 q102)
     let q270 := RankCircuits.Cash.Proof.node q228 q102
     have q271 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q270
     have q272 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q269 q271
     have q273 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q270) q117
     have q274 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q272 q273
     have q276 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q63 q66) (@RankCircuits.Cash.Proof.both ℝ _ _ q55 _ q61 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q72 _ q18 _ _ _ _ q79
       (@RankCircuits.Cash.Proof.both ℝ _ q73 q56 q19 q60 _ _ _ q15 q58 q40) q40) q59 q40)
     have q277 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q69) q276 (@RankCircuits.Cash.Proof.right1 ℝ _ _ q61 q71 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q71 q61)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q278 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q277 (And.left (And.right q77))
     have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q17) rfl
     have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q14) rfl
     have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q27) rfl
     let q282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
     have q283 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q280 q281 (@RankCircuits.Cash.Proof.aj ℝ q12 q19 q282)
     let q284 := RankCircuits.Cash.Proof.node q19 q282
     have q285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q279 q283 (@RankCircuits.Cash.Proof.aj ℝ q12 q18 q284)
     have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q21) rfl
     have q287 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q18 q284) q24
     have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q285 q286 q287
     have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q17) rfl
     have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q14) rfl
     have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q27) rfl
     have q292 := @RankCircuits.Cash.Proof.mulL ℝ _ q19 q282 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q73 q30 q263 q290 q291 (@RankCircuits.Cash.Proof.aj ℝ q12 q73 q30)
     have q293 := @RankCircuits.Cash.Proof.mulL ℝ _ q18 q284 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q72 q263 q264 q289 q292 (@RankCircuits.Cash.Proof.aj ℝ q12 q72 q263)
     have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q21) rfl
     have q295 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.node q18 q284) q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q264 q163 (RankCircuits.Cash.Proof.node q264 q163) q293 q294
       (@RankCircuits.Cash.Proof.aj ℝ q12 q264 q163)
     let q297 := RankCircuits.Cash.Proof.node q60 q30
     have q298 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.aj ℝ q12 q60 q30) (@RankCircuits.Cash.Proof.azl ℝ q12 q297)
     have q299 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q41 q298 (@RankCircuits.Cash.Proof.azl ℝ q12 q297)
     have q300 := @RankCircuits.Cash.Proof.left0 ℝ _ q61 q71 q163 q164 (RankCircuits.Cash.Proof.node q164 q71) (@RankCircuits.Cash.Proof.ajs ℝ q12 q61 q163) (@RankCircuits.Cash.Proof.aj ℝ q12 q164 q71)
     have q301 := @RankCircuits.Cash.Proof.aj ℝ q12 q297 (RankCircuits.Cash.Proof.node q164 q71)
     have q302 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q299 q300 q301
     have q306 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q307 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q308 := @RankCircuits.Cash.Proof.both ℝ _ q228 q102 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q103) q173 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q307 q256 q40
     have q309 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q306 q308 q40
     have q310 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q309 q253 q40
     have q314 := fun (q1 : ¬q7 ≤ Nat.cast (q8 + 1) / q10) => have q223 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q222 (@RankCircuits.Cash.Proof.negLE ℝ _ q7 _ q1) :);
       have q231 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q223 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q96 rfl) q230 :); have q240 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q231
       (RankCircuits.Cash.Proof.heqMul _ _ _ q150 q239) (@RankCircuits.Cash.Proof.both ℝ _ q228 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q228 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q228 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       (@RankCircuits.Cash.Proof.both ℝ _ q153 q212 q136 q203 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q135 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q202 _ _ (@Eq.refl Bool true)) q40)
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q241 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q215 q240 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q228 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q207 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q228) (@RankCircuits.Cash.Proof.azl ℝ _ _))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q250 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q185 q241 q249 :); have q261 := (fun
       (q49 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q33 q24)) => have q87 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q78 q49 q86 :);
       have q122 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q87 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q96 rfl) q121 :);
       have q157 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q122 q156 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q117 _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.left0 ℝ _ _ q117 _ _ q117 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q118 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q117)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q117)) :);
       have q260 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q157 q250 q259 :); (RankCircuits.Cash.Proof.hfalse q260 :) :);
       have q275 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q267 q241 q274 :); have q312 := (fun (q262 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
       (RankCircuits.Cash.Proof.node q264 q163)) => have q296 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q262 q288) q295 :); have q303 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q278 q296 q302 :);
       have q304 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q303 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q96 rfl) (@RankCircuits.Cash.Proof.mulL ℝ _ q297 _ _ _ _ _
       (@RankCircuits.Cash.Proof.mulL ℝ _ q60 q30 _ q173 _ _ q170 q100 (@RankCircuits.Cash.Proof.ajs ℝ _ q173 _)) (@RankCircuits.Cash.Proof.mulL ℝ _ q164 q71 _ q182 _ _ q181 q116 (@RankCircuits.Cash.Proof.ajs ℝ _ q182 _))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q305 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q304 q156 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q182 _
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q182 _ _ q182 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q118 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q182))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q182)) :); have q311 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q275 q305 q310 :); (RankCircuits.Cash.Proof.hfalse q311 :) :);
       (Or.elim (Or.imp q37 q47 (And.right (And.right q48))) q261 q312 :)
     exact Classical.byContradiction q314)

set_option maxHeartbeats 4000000 in
theorem linearize {s : Multiset ι} (h : s.card ≤ 2 * P.s.T) :
    |w.marg s - (s.map fun i => w.marg {i}).sum| ≤ s.card / (P.s.T : ℝ)^4 := by
  induction s using Multiset.induction with
  | empty => simp [w.marg_zero]
  | cons j s ih =>
    rw [Multiset.card_cons] at h ⊢

    rw [Multiset.map_cons,Multiset.sum_cons,← Multiset.singleton_add,add_comm _ s]
    have b : s.card ≤ 2 * P.s.T := by omega
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := marg w (s + {j})
     let q3 := marg w {j}
     let q4 := Multiset.sum (Multiset.map (fun i => marg w {i}) s)
     let q5 := q2 - (q3 + q4)
     let q6 := |q5|
     let q7 := Multiset.card s
     let q8 : ℝ := Nat.cast (Scale.T P.s)
     let q9 := q8 ^ 4
     let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q12 := |q5|
     have q13 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q11 q4) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q14 := @RankCircuits.Cash.Proof.azl ℝ q11 RankCircuits.Cash.Proof.z
     let q15 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q17 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q16 q18 q14
     let q20 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
     let q22 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15
     let q23 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
     let q24 := RankCircuits.Cash.Proof.node q22 q23
     have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q19) (@RankCircuits.Cash.Proof.aj ℝ q11 q21 q24)
     let q26 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
     have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q6) q27
     let q29 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26
     let q30 := RankCircuits.Cash.Proof.node q21 q29
     have q31 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q11 q21 q29) (@RankCircuits.Cash.Proof.aj ℝ q11 q30 q24)
     have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q25 q28 q31
     have q34 := fun (q10 : q12 = q5) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q32 q10
     have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15
     let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17
     have q41 := @RankCircuits.Cash.Proof.both ℝ _ q22 q23 q39 q40 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q37 q38 q14
     have q42 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q41 q14
     have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q42) q28 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q29 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q29) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q45 := fun (q35 : q12 = -q5) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q43 q35
     have q46 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q11 q5)
     let q48 := RankCircuits.Cash.Proof.node q30 q24
     have q49 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q50 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q49
     have q51 := Grains.Proof.lower _ _ _ q50 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q52 := Grains.Proof.lower _ _ _ q51 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q53 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q54 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q55 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q52 q53) (Grains.Proof.head _ _ _ _ q54)
     have q56 := Grains.Proof.lower _ _ _ q55 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q54))
     have q57 := Grains.Proof.pre_pos _ 1 _ q56 Grains.Proof.eps_pos
     have q58 := Grains.Proof.pre_pos _ 4 _ q56 Grains.Proof.eps_pos
     have q59 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q3) q16
     have q60 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (marg w s)
     let q61 := RankCircuits.Cash.Proof.pre (marg w s) 1 RankCircuits.Cash.Proof.eps
     have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q61
     have q64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q60 q62) (@RankCircuits.Cash.Proof.aj ℝ q11 q21 q63)
     let q65 := RankCircuits.Cash.Proof.node q21 q63
     have q66 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q64 q59 (@RankCircuits.Cash.Proof.aj ℝ q11 q65 q22)
     have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q68 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q67 q14
     have q69 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q68 q37 q14
     let q70 := marg w (s + {j}) - marg w s - q3
     let q71 := |q70|
     let q72 := RankCircuits.Cash.Proof.pre q71 1 RankCircuits.Cash.Proof.eps
     let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q72
     let q74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q61
     let q75 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q20
     let q76 := RankCircuits.Cash.Proof.node q74 q73
     have q77 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q11 q73 q74) (@RankCircuits.Cash.Proof.aj ℝ q11 q75 q76)
     have q78 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q75 q76) q39
     have q79 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q71) (RankCircuits.Cash.Proof.normNeg _ _ _ q66 q69) (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q77 q78)
     let q80 := |q70|
     let q81 := -q70
     have q82 := @And.right (0 ≤ q80) (q70 ≤ q80 ∧ q81 ≤ q80 ∧ (q80 = q70 ∨ q80 = q81)) (@RankCircuits.Cash.Rules.abs_rule ℝ q11 q70)
     have q83 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q79 (And.left q82)
     have q84 := Grains.Proof.pre_pos _ 6 _ q56 Grains.Proof.eps_pos
     have q85 := RankCircuits.Cash.Proof.preR q8 _ _ _ 6 (@RankCircuits.Cash.Proof.epsR ℝ q11 q61)
     have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
     have q87 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q72 RankCircuits.Cash.Proof.eps q72 6 (@RankCircuits.Cash.Proof.epsR ℝ q11 q72)
     have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 (@Eq.refl Bool true)
     let q89 := RankCircuits.Cash.Proof.pre q8 6 q61
     let q90 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q89
     let q91 := RankCircuits.Cash.Proof.pre q8 6 q72
     let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q91
     have q93 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q88 (@RankCircuits.Cash.Proof.aj ℝ q11 q90 q92)
     have q94 := RankCircuits.Cash.Proof.preR q8 _ _ _ 6 (@RankCircuits.Cash.Proof.epsR ℝ q11 q20)
     have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q94 rfl
     let q96 := RankCircuits.Cash.Proof.pre q8 6 q20
     let q97 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q96
     let q98 := RankCircuits.Cash.Proof.node q90 q92
     have q99 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q93 (@RankCircuits.Cash.Proof.aj ℝ q11 q97 q98)
     have q100 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q15 RankCircuits.Cash.Proof.eps q15 6 (@RankCircuits.Cash.Proof.epsR ℝ q11 q15)
     have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 (@Eq.refl Bool true)
     let q102 := RankCircuits.Cash.Proof.pre q8 6 q15
     let q103 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102
     have q104 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q97 q98) q103
     have q105 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q99 q101 q104
     have q106 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q83 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q84 rfl) q105
     let q107 := q8 ^ 6
     have q108 := @RankCircuits.Cash.Rules.div_rule ℝ q11 (Nat.cast q7) q107
     let q109 : ℝ := Nat.cast q7
     let q110 := RankCircuits.Cash.Proof.pre q107⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q111 := RankCircuits.Cash.Proof.preL q109 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q110)
     have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 (@Eq.refl Bool true)
     have q113 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q109) (@RankCircuits.Cash.Proof.normAtom ℝ q11 (q107⁻¹)) q112
     have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q115 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72
     have q116 := @RankCircuits.Cash.Proof.normNeg ℝ _ q71 q73 q115 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q71) q114
     let q117 := RankCircuits.Cash.Proof.pre q109 1 q110
     have q118 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q117) q115
     have q119 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q108 q113) q116 q118
     have q120 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q119 (step w j b)
     have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q87 rfl
     have q122 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q117 RankCircuits.Cash.Proof.eps q117 6 (@RankCircuits.Cash.Proof.epsR ℝ q11 q117)
     have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 (@Eq.refl Bool true)
     let q124 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q91
     have q125 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 6 q117)) q124
     have q126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q123 q121 q125
     have q127 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q120 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q84 rfl) q126
     have q128 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
     have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q128) rfl
     have q130 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q8 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q8)) q129
     have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 1 q128) rfl
     have q132 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q130 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q8) q131
     have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 3 3 q128) rfl
     have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q132 q133
     have q135 := RankCircuits.Cash.Proof.preL q8 _ _ _ 6 (@RankCircuits.Cash.Proof.epsL ℝ q11 q110)
     have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
     have q137 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 6 q110)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q138 := Grains.Proof.invert _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.normAtom ℝ q11 (q107⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q84 rfl) q136 q137
     let q139 := RankCircuits.Cash.Proof.pre q109 1 RankCircuits.Cash.Proof.eps
     have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q139) rfl
     have q141 := @RankCircuits.Cash.Proof.preR ℝ _ q109 q110 RankCircuits.Cash.Proof.eps q110 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q110)
     have q142 := @RankCircuits.Cash.Proof.preL ℝ _ q8 q110 q139 q117 6 q141
     have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q142 (@Eq.refl Bool true)
     have q144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q140 q143 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q145 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q127 (RankCircuits.Cash.Proof.heqMul _ _ _ q138 q144) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q124 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q124))
     have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q147 := @RankCircuits.Cash.Proof.left1 ℝ _ q90 q92 q124 RankCircuits.Cash.Proof.z q90 q146 (@RankCircuits.Cash.Proof.azr ℝ q11 q90)
     let q148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q139
     let q149 := RankCircuits.Cash.Proof.node q97 q148
     have q150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q11 q97 q148) q147 (@RankCircuits.Cash.Proof.aj ℝ q11 q149 q90)
     have q151 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q149 q90) q103
     have q152 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q150 q151
     have q153 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q106 q145 q152
     have q154 := RankCircuits.Cash.Proof.preB q8 _ _ _ 6 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q20)
     have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q154 rfl
     have q156 := RankCircuits.Cash.Proof.preR q8 _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q139)
     have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 rfl
     let q158 := RankCircuits.Cash.Proof.pre q8 10 q20
     let q159 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q158
     let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 4 q139)
     have q161 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q155 q157 (@RankCircuits.Cash.Proof.aj ℝ q11 q159 q160)
     have q162 := RankCircuits.Cash.Proof.preB q8 _ _ _ 6 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q61)
     have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q162 rfl
     let q164 := RankCircuits.Cash.Proof.node q159 q160
     let q165 := RankCircuits.Cash.Proof.pre q8 10 q61
     let q166 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q165
     have q167 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q163 (@RankCircuits.Cash.Proof.ajs ℝ q11 q164 q166)
     have q168 := RankCircuits.Cash.Proof.preB q8 _ _ _ 6 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q15)
     have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q168 rfl
     let q170 := RankCircuits.Cash.Proof.node q166 q164
     let q171 := RankCircuits.Cash.Proof.pre q8 10 q15
     let q172 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q171
     have q173 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q167 q169 (@RankCircuits.Cash.Proof.aj ℝ q11 q170 q172)
     have q174 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q153 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q173
     have q175 := @RankCircuits.Cash.Rules.div_rule ℝ q11 (Nat.cast (q7 + 1)) q9
     let q176 := RankCircuits.Cash.Proof.pre q9⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q176) (@Eq.refl Bool true)
     have q178 := RankCircuits.Cash.Proof.preL q109 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q176)
     have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 (@Eq.refl Bool true)
     let q180 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q176
     let q181 := RankCircuits.Cash.Proof.pre q109 1 q176
     let q182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181
     have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q179 (@RankCircuits.Cash.Proof.aj ℝ q11 q180 q182)
     have q184 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatAdd ℝ _ q7 _) (@RankCircuits.Cash.Proof.normAdd ℝ _ q109 _ q148 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q109)
       (@RankCircuits.Cash.Proof.normNat ℝ _ 1) (@RankCircuits.Cash.Proof.ajs ℝ _ q148 _))) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q183
     have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q187 := @RankCircuits.Cash.Proof.both ℝ _ q180 q182 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q176) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q181) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q185 q186 q14
     have q188 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q175 q184) q187
     have q189 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q6) q188 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q191 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q176 RankCircuits.Cash.Proof.eps q176 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q176)
     have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q191 (@Eq.refl Bool true)
     have q193 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q181 RankCircuits.Cash.Proof.eps q181 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q181)
     have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q193 (@Eq.refl Bool true)
     let q195 := RankCircuits.Cash.Proof.pre q8 4 q176
     let q196 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q195
     let q197 := RankCircuits.Cash.Proof.pre q8 4 q181
     let q198 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q197
     have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q192 q194 (@RankCircuits.Cash.Proof.aj ℝ q11 q196 q198)
     have q200 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q26 RankCircuits.Cash.Proof.eps q26 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q26)
     have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q200 (@Eq.refl Bool true)
     let q202 := RankCircuits.Cash.Proof.pre q8 4 q26
     let q203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q202
     have q204 := @RankCircuits.Cash.Proof.aj ℝ q11 q203 (RankCircuits.Cash.Proof.node q196 q198)
     have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q201 q199 q204
     have q207 := RankCircuits.Cash.Proof.preL q8 _ _ _ 4 (@RankCircuits.Cash.Proof.epsL ℝ q11 q176)
     have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q207 rfl
     have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 2 q128) rfl
     have q210 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q130 q209
     let q211 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q195
     have q212 := @RankCircuits.Cash.Proof.ajs ℝ q11 q211 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q213 := Grains.Proof.invert _ _ _ _ _ q210 (@RankCircuits.Cash.Proof.normAtom ℝ q11 (q9⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q208 q212
     have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q195) (@Eq.refl Bool true)
     have q215 := RankCircuits.Cash.Proof.preR q109 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q11 q176)
     have q216 := @RankCircuits.Cash.Proof.preL ℝ _ q8 q176 q139 q181 4 q215
     have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q216 (@Eq.refl Bool true)
     let q218 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q197
     have q219 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q214 q217 (@RankCircuits.Cash.Proof.aj ℝ q11 q211 q218)
     have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q128 rfl
     have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q139) rfl
     have q222 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q220 q221 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q223 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q139
     have q224 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q223) (RankCircuits.Cash.Proof.node q211 q218)
     have q225 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q222 q219 q224
     let q227 := marg w s - q4
     let q228 := |q227|
     have q229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q62 q38 q14
     have q230 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q4 q74 q23 _ q60 (@RankCircuits.Cash.Proof.normNeg ℝ _ q4 q40 q23 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q4) q18)
       (@RankCircuits.Cash.Proof.aj ℝ _ q74 q23)) q229
     let q231 := RankCircuits.Cash.Proof.pre q228 1 RankCircuits.Cash.Proof.eps
     let q232 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q231
     have q233 := @RankCircuits.Cash.Proof.aj ℝ q11 q63 (RankCircuits.Cash.Proof.node q40 q232)
     have q234 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q11 q232 q40) q233
     have q235 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q228) q230 q234
     let q236 := |q227|
     let q237 := -q227
     have q238 := @And.right (0 ≤ q236) (q227 ≤ q236 ∧ q237 ≤ q236 ∧ (q236 = q227 ∨ q236 = q237)) (@RankCircuits.Cash.Rules.abs_rule ℝ q11 q227)
     have q239 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q235 (And.left q238)
     have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q20) rfl
     have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q26) rfl
     let q242 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
     have q243 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q240 q241 (@RankCircuits.Cash.Proof.aj ℝ q11 q75 q242)
     have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q15) rfl
     have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q17) rfl
     let q246 := RankCircuits.Cash.Proof.node q39 q40
     have q247 := @RankCircuits.Cash.Proof.mulL ℝ _ q22 q23 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q39 q40 q246 q244 q245 (@RankCircuits.Cash.Proof.aj ℝ q11 q39 q40)
     let q248 := RankCircuits.Cash.Proof.node q75 q242
     have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q243 q247 (@RankCircuits.Cash.Proof.aj ℝ q11 q248 q246)
     have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q20) rfl
     have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q26) rfl
     have q252 := @RankCircuits.Cash.Proof.mulL ℝ _ q75 q242 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q21 q29 q30 q250 q251 (@RankCircuits.Cash.Proof.aj ℝ q11 q21 q29)
     have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q15) rfl
     have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q17) rfl
     have q255 := @RankCircuits.Cash.Proof.mulL ℝ _ q39 q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q22 q23 q24 q253 q254 (@RankCircuits.Cash.Proof.aj ℝ q11 q22 q23)
     have q256 := @RankCircuits.Cash.Proof.mulL ℝ _ q248 q246 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q30 q24 q48 q252 q255 (@RankCircuits.Cash.Proof.aj ℝ q11 q30 q24)
     let q258 := RankCircuits.Cash.Proof.node q63 q29
     have q259 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q11 q63 q29) (@RankCircuits.Cash.Proof.aj ℝ q11 q21 q258)
     have q260 := @RankCircuits.Cash.Proof.right1 ℝ _ q22 q23 q40 RankCircuits.Cash.Proof.z q22 q18 (@RankCircuits.Cash.Proof.azr ℝ q11 q22)
     let q261 := RankCircuits.Cash.Proof.node q22 q232
     have q262 := @RankCircuits.Cash.Proof.left0 ℝ _ q40 q232 q24 q22 q261 q260 (@RankCircuits.Cash.Proof.aj ℝ q11 q22 q232)
     have q263 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q21 q258) q261
     have q264 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q259 q262 q263
     have q266 := RankCircuits.Cash.Proof.preR q8 _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q20)
     have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q266 rfl
     have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q200 rfl
     have q269 := RankCircuits.Cash.Proof.preR q8 _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q61)
     have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q269 rfl
     let q271 := RankCircuits.Cash.Proof.pre q8 4 q61
     let q272 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q271
     let q273 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q202
     have q274 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q268 (@RankCircuits.Cash.Proof.ajs ℝ q11 q272 q273)
     let q275 := RankCircuits.Cash.Proof.pre q8 4 q20
     let q276 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q275
     let q277 := RankCircuits.Cash.Proof.node q273 q272
     have q278 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q267 q274 (@RankCircuits.Cash.Proof.ajs ℝ q11 q276 q277)
     have q279 := RankCircuits.Cash.Proof.preR q8 _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q15)
     have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q279 rfl
     have q281 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q231 RankCircuits.Cash.Proof.eps q231 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q231)
     have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q281 (@Eq.refl Bool true)
     let q283 := RankCircuits.Cash.Proof.pre q8 4 q15
     let q284 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q283
     let q285 := RankCircuits.Cash.Proof.pre q8 4 q231
     let q286 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q285
     have q287 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q280 q282 (@RankCircuits.Cash.Proof.aj ℝ q11 q284 q286)
     have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q278 q287 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q290 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q202 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q291 := @RankCircuits.Cash.Proof.right0 ℝ _ q273 q272 q203 RankCircuits.Cash.Proof.z q272 q290 (@RankCircuits.Cash.Proof.azl ℝ q11 q272)
     let q292 := RankCircuits.Cash.Proof.node q272 q276
     have q293 := @RankCircuits.Cash.Proof.right0 ℝ _ q277 q276 q203 q272 q292 q291 (@RankCircuits.Cash.Proof.aj ℝ q11 q272 q276)
     have q294 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q293 (@RankCircuits.Cash.Proof.aj ℝ q11 q223 q292)
     let q295 := RankCircuits.Cash.Proof.node q223 q292
     have q296 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q295
     have q297 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q294 q296
     have q298 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q295) (RankCircuits.Cash.Proof.node q284 q286)
     have q299 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q297 q298
     let q301 := RankCircuits.Cash.Proof.pre q8 6 RankCircuits.Cash.Proof.eps
     have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q301) rfl
     have q303 := RankCircuits.Cash.Proof.preR q8 _ _ _ 6 (@RankCircuits.Cash.Proof.epsR ℝ q11 q139)
     have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q303 rfl
     have q305 := RankCircuits.Cash.Proof.preB q8 _ _ _ 4 6 (@RankCircuits.Cash.Proof.epsR ℝ q11 q61)
     have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q305 rfl
     have q307 := RankCircuits.Cash.Proof.preB q8 _ _ _ 4 6 (@RankCircuits.Cash.Proof.epsR ℝ q11 q20)
     have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q307 rfl
     let q309 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q165
     let q310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q158
     have q311 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q306 q308 (@RankCircuits.Cash.Proof.aj ℝ q11 q309 q310)
     let q312 := RankCircuits.Cash.Proof.pre q8 6 q139
     let q313 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q312
     let q314 := RankCircuits.Cash.Proof.node q309 q310
     have q315 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q304 q311 (@RankCircuits.Cash.Proof.ajs ℝ q11 q313 q314)
     have q316 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q302 q315 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q317 := RankCircuits.Cash.Proof.preB q8 _ _ _ 4 6 (@RankCircuits.Cash.Proof.epsR ℝ q11 q15)
     have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q317 rfl
     have q319 := RankCircuits.Cash.Proof.preB q8 _ _ _ 4 6 (@RankCircuits.Cash.Proof.epsR ℝ q11 q231)
     have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q319 rfl
     let q321 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q171
     let q322 := RankCircuits.Cash.Proof.pre q8 10 q231
     let q323 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q322
     have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q318 q320 (@RankCircuits.Cash.Proof.ajs ℝ q11 q321 q323)
     let q325 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q301
     let q326 := RankCircuits.Cash.Proof.node q314 q313
     let q327 := RankCircuits.Cash.Proof.node q325 q326
     let q328 := RankCircuits.Cash.Proof.node q323 q321
     have q329 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q316 q324 (@RankCircuits.Cash.Proof.aj ℝ q11 q327 q328)
     have q331 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q332 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q158 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q333 := @RankCircuits.Cash.Proof.left0 ℝ _ q159 q160 q310 RankCircuits.Cash.Proof.z q160 q332 (@RankCircuits.Cash.Proof.azl ℝ q11 q160)
     have q334 := @RankCircuits.Cash.Proof.both ℝ _ q166 q164 q309 q310 RankCircuits.Cash.Proof.z q160 q160 q331 q333 (@RankCircuits.Cash.Proof.azl ℝ q11 q160)
     let q335 := RankCircuits.Cash.Proof.node q160 q313
     have q336 := @RankCircuits.Cash.Proof.right0 ℝ _ q314 q313 q170 q160 q335 q334 (@RankCircuits.Cash.Proof.aj ℝ q11 q160 q313)
     let q337 := RankCircuits.Cash.Proof.node q325 q335
     have q338 := @RankCircuits.Cash.Proof.right1 ℝ _ q325 q326 q170 q335 q337 q336 (@RankCircuits.Cash.Proof.aj ℝ q11 q325 q335)
     have q339 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q340 := @RankCircuits.Cash.Proof.right1 ℝ _ q323 q321 q172 RankCircuits.Cash.Proof.z q323 q339 (@RankCircuits.Cash.Proof.azr ℝ q11 q323)
     have q341 := @RankCircuits.Cash.Proof.both ℝ _ q170 q172 q327 q328 q337 q323 (RankCircuits.Cash.Proof.node q337 q323) q338 q340 (@RankCircuits.Cash.Proof.aj ℝ q11 q337 q323)
     have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 4 2 q128) rfl
     have q344 := RankCircuits.Cash.Proof.preL q8 _ _ _ 4 (@RankCircuits.Cash.Proof.epsL ℝ q11 q139)
     have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q344 rfl
     have q346 := RankCircuits.Cash.Proof.preB q8 _ _ _ 4 2 (@RankCircuits.Cash.Proof.epsL ℝ q11 q139)
     have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q346 rfl
     have q348 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q345 q347 (@RankCircuits.Cash.Proof.aj ℝ q11 q160 q313)
     have q349 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q343 q348 (@RankCircuits.Cash.Proof.aj ℝ q11 q325 q335)
     have q350 := @RankCircuits.Cash.Proof.preB ℝ _ q8 RankCircuits.Cash.Proof.eps q231 q231 4 6 (@RankCircuits.Cash.Proof.epsL ℝ q11 q231)
     have q351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q350 (@Eq.refl Bool true)
     have q352 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q349 q351 (@RankCircuits.Cash.Proof.aj ℝ q11 q337 q323)
     have q354 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 4 q128) rfl
     have q355 := RankCircuits.Cash.Proof.preB q8 _ _ _ 2 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q139)
     have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q355 rfl
     have q357 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q157 q356 (@RankCircuits.Cash.Proof.aj ℝ q11 q160 q313)
     have q358 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q354 q357 (@RankCircuits.Cash.Proof.aj ℝ q11 q325 q335)
     have q359 := RankCircuits.Cash.Proof.preB q8 _ _ _ 6 4 (@RankCircuits.Cash.Proof.epsR ℝ q11 q231)
     have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q359 rfl
     have q361 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q358 q360 (@RankCircuits.Cash.Proof.aj ℝ q11 q337 q323)
     have q363 := @RankCircuits.Cash.Rules.div_rule ℝ q11 (Nat.cast q7) q9
     have q364 := Eq.trans q363 (@RankCircuits.Cash.Proof.normMul ℝ _ q109 _ q148 q180 q182 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q109) (@RankCircuits.Cash.Proof.normAtom ℝ q11 (q9⁻¹)) q179)
     have q365 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q366 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q231
     have q367 := @RankCircuits.Cash.Proof.normNeg ℝ _ q228 q232 q366 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q228) q365
     have q368 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q364 q367 (@RankCircuits.Cash.Proof.aj ℝ q11 q182 q366)
     have q369 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q368 (ih b)
     have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q193 rfl
     have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q281 rfl
     let q372 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q285
     have q373 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q370 q371 (@RankCircuits.Cash.Proof.aj ℝ q11 q218 q372)
     have q374 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q369 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q373
     have q375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q216 rfl
     have q376 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q211 q223 q148 q198 (RankCircuits.Cash.Proof.node q148 q198) q140 q375 (@RankCircuits.Cash.Proof.aj ℝ q11 q148 q198)
     have q377 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q197 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q378 := @RankCircuits.Cash.Proof.left0 ℝ _ q218 q372 q198 RankCircuits.Cash.Proof.z q372 q377 (@RankCircuits.Cash.Proof.azl ℝ q11 q372)
     have q379 := @RankCircuits.Cash.Proof.right1 ℝ _ q148 q198 (RankCircuits.Cash.Proof.node q218 q372) q372 (RankCircuits.Cash.Proof.node q148 q372) q378 (@RankCircuits.Cash.Proof.aj ℝ q11 q148 q372)
     have q380 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q374 (RankCircuits.Cash.Proof.heqMul _ _ _ q213 q376) q379
     have q381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q303 rfl
     have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q319 rfl
     let q383 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q312
     have q384 := @RankCircuits.Cash.Proof.aj ℝ q11 q383 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q322)
     have q385 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q381 q382 q384
     have q386 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q380 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q84 rfl) q385
     have q387 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q322 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q388 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q312 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q389 := @RankCircuits.Cash.Proof.left1 ℝ _ q160 q313 q383 RankCircuits.Cash.Proof.z q160 q388 (@RankCircuits.Cash.Proof.azr ℝ q11 q160)
     let q390 := RankCircuits.Cash.Proof.node q325 q160
     have q391 := @RankCircuits.Cash.Proof.left1 ℝ _ q325 q335 q383 q160 q390 q389 (@RankCircuits.Cash.Proof.aj ℝ q11 q325 q160)
     have q392 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q391 q387 (@RankCircuits.Cash.Proof.azr ℝ q11 q390)
     have q395 := @RankCircuits.Cash.Rules.castNatMul ℝ q11 2 (Scale.T P.s)
     let q396 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
     have q397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q396) rfl
     have q398 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q11 2) (@RankCircuits.Cash.Proof.normAtom ℝ q11 q8) q397
     have q399 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q400 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q109) q399
     have q401 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q396) q223
     have q402 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q395 q398) q400 q401
     have q403 := @RankCircuits.Cash.Proof.sendCmp ℝ q11 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q7 (2 * Scale.T P.s) b
     have q404 := RankCircuits.Cash.Proof.certify _ _ _ _ q402 q403
     have q406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q396) rfl
     have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q128) rfl
     have q408 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q406 q407 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q410 := Grains.Proof.step _ _ _ q55 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q54)) 0 1 _ 1 _ _ (Grains.Proof.nil q8) rfl
     have q411 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q52 q53) (Grains.Proof.head _ _ _ _ q54) 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q396 q410 rfl
     have q412 := Grains.Proof.step _ _ _ q52 q53 0 0 _ 64000000 RankCircuits.Cash.Proof.eps q396 q411 rfl
     have q413 := Grains.Proof.step _ _ _ q51 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048000000 RankCircuits.Cash.Proof.eps q396 q412 rfl
     have q414 := Grains.Proof.step _ _ _ q50 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q396 q413 rfl
     have q415 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q49 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q396 q414 rfl
     let q416 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q396
     have q417 := Grains.Proof.repay 1000000 65536000000 13 RankCircuits.Cash.Proof.eps q396 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q416) (Grains.Proof.b_one 1000000 rfl) q415 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q418 := @RankCircuits.Cash.Proof.hpos ℝ q11 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 2, 0⟩) q128 rfl
     have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q396) rfl
     have q421 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q396)
     have q422 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q419 q420 q421
     have q423 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q417 q418 q422
     have q424 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q57 rfl
     have q425 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q416
     have q426 := @RankCircuits.Cash.Proof.aLeaf ℝ q11 q396 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q427 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q426 q425
     have q428 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q423 q424 q427
     have q432 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q228 q237 q232 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q228)
       (@RankCircuits.Cash.Proof.normNeg ℝ _ q237 _ _ q230 (@RankCircuits.Cash.Proof.both ℝ _ q63 q40 q74 q23 _ _ _ q67 q18 q14)) (@RankCircuits.Cash.Proof.right1 ℝ _ q74 q23 q232 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q232 q23)
       (@RankCircuits.Cash.Proof.aj ℝ _ q74 _))) (And.left (And.right q238))
     let q433 := RankCircuits.Cash.Proof.node q74 q29
     have q434 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q11 q74 q29) (@RankCircuits.Cash.Proof.aj ℝ q11 q75 q433)
     have q435 := @RankCircuits.Cash.Proof.right1 ℝ _ q39 q40 q23 RankCircuits.Cash.Proof.z q39 q38 (@RankCircuits.Cash.Proof.azr ℝ q11 q39)
     let q436 := RankCircuits.Cash.Proof.node q39 q232
     have q437 := @RankCircuits.Cash.Proof.left0 ℝ _ q23 q232 q246 q39 q436 q435 (@RankCircuits.Cash.Proof.aj ℝ q11 q39 q232)
     have q438 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q75 q433) q436
     have q439 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q434 q437 q438
     have q441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q266 rfl
     have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q269 rfl
     let q443 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q271
     have q444 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q442 q268 (@RankCircuits.Cash.Proof.ajs ℝ q11 q443 q273)
     let q445 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q275
     let q446 := RankCircuits.Cash.Proof.node q273 q443
     have q447 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q441 q444 (@RankCircuits.Cash.Proof.ajs ℝ q11 q445 q446)
     have q448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q279 rfl
     let q449 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q283
     have q450 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q448 q282 (@RankCircuits.Cash.Proof.aj ℝ q11 q449 q286)
     let q451 := RankCircuits.Cash.Proof.node q449 q286
     have q452 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q446 q445) q451
     have q453 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q447 q450 q452
     have q455 := @RankCircuits.Cash.Proof.right0 ℝ _ q273 q443 q203 RankCircuits.Cash.Proof.z q443 q290 (@RankCircuits.Cash.Proof.azl ℝ q11 q443)
     let q456 := RankCircuits.Cash.Proof.node q443 q445
     have q457 := @RankCircuits.Cash.Proof.right0 ℝ _ q446 q445 q203 q443 q456 q455 (@RankCircuits.Cash.Proof.aj ℝ q11 q443 q445)
     have q458 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q457 (@RankCircuits.Cash.Proof.aj ℝ q11 q223 q456)
     let q459 := RankCircuits.Cash.Proof.node q223 q456
     have q460 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q459
     have q461 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q458 q460
     have q462 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q459) q451
     have q463 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q461 q462
     have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q305 rfl
     have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q307 rfl
     let q467 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q301
     let q468 := RankCircuits.Cash.Proof.node q166 q159
     have q469 := @RankCircuits.Cash.Proof.mulL ℝ _ q443 q445 q467 q166 q159 q468 q465 q466 (@RankCircuits.Cash.Proof.aj ℝ q11 q166 q159)
     have q470 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q304 q469 (@RankCircuits.Cash.Proof.ajs ℝ q11 q313 q468)
     let q471 := RankCircuits.Cash.Proof.node q468 q313
     have q472 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q302 q470 (@RankCircuits.Cash.Proof.aj ℝ q11 q325 q471)
     have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q317 rfl
     let q474 := RankCircuits.Cash.Proof.node q323 q172
     have q475 := @RankCircuits.Cash.Proof.mulL ℝ _ q449 q286 q467 q172 q323 q474 q473 q320 (@RankCircuits.Cash.Proof.ajs ℝ q11 q172 q323)
     have q476 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q325 q471) q474
     have q477 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q472 q475 q476
     have q479 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q480 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q479 q62 q14
     have q481 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q75 q74) q39 q65 q22 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q480 q16 q14
     have q482 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q66 q69) q481
     have q483 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q71) q482 (@RankCircuits.Cash.Proof.right0 ℝ _ q65 q22 q73 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q21 q63 q73 _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ q73 q63) (@RankCircuits.Cash.Proof.aj ℝ _ q21 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q22))
     have q484 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q483 (And.left (And.right q82))
     have q485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q100 rfl
     have q486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
     have q487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q85 rfl
     let q488 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q89
     have q489 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q487 q88 (@RankCircuits.Cash.Proof.aj ℝ q11 q488 q92)
     let q490 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96
     let q491 := RankCircuits.Cash.Proof.node q488 q92
     have q492 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q486 q489 (@RankCircuits.Cash.Proof.aj ℝ q11 q490 q491)
     let q493 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q102
     have q494 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q490 q491) q493
     have q495 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q492 q485 q494
     have q496 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q484 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q84 rfl) q495
     have q497 := @RankCircuits.Cash.Proof.left1 ℝ _ q488 q92 q124 RankCircuits.Cash.Proof.z q488 q146 (@RankCircuits.Cash.Proof.azr ℝ q11 q488)
     let q498 := RankCircuits.Cash.Proof.node q490 q148
     have q499 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q11 q490 q148) q497 (@RankCircuits.Cash.Proof.aj ℝ q11 q498 q488)
     have q500 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q498 q488) q493
     have q501 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q499 q500
     have q502 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q496 q145 q501
     have q503 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q168 rfl
     have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q162 rfl
     have q505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 rfl
     let q506 := RankCircuits.Cash.Proof.node q310 q160
     have q507 := @RankCircuits.Cash.Proof.mulL ℝ _ q490 q148 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 4 RankCircuits.Cash.Proof.eps)) q310 q160 q506 q505 q157 (@RankCircuits.Cash.Proof.aj ℝ q11 q310 q160)
     have q508 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q507 q504 (@RankCircuits.Cash.Proof.ajs ℝ q11 q506 q309)
     have q509 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q309 q506) q321
     have q510 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q508 q503 q509
     have q511 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q502 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q510
     have q512 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q468 q313 _ q160 q335 (@RankCircuits.Cash.Proof.both ℝ _ q166 q159 q309 q506 _ q160 q160 q331
       (@RankCircuits.Cash.Proof.right0 ℝ _ q310 q160 q159 _ q160 q332 (@RankCircuits.Cash.Proof.azl ℝ q11 q160)) (@RankCircuits.Cash.Proof.azl ℝ q11 q160)) (@RankCircuits.Cash.Proof.aj ℝ q11 q160 q313))
       (@RankCircuits.Cash.Proof.aj ℝ q11 q325 q335)
     have q513 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q339 (@RankCircuits.Cash.Proof.azr ℝ q11 q323)
     have q514 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q512 q513 (@RankCircuits.Cash.Proof.aj ℝ q11 q337 q323)
     have q525 := fun (q1 : ¬q6 ≤ Nat.cast (q7 + 1) / q9) => have q190 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q189 (@RankCircuits.Cash.Proof.negLE ℝ _ q6 _ q1) :);
       have q206 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q190 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q205 :); have q226 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q206
       (RankCircuits.Cash.Proof.heqMul _ _ _ q213 q225) (@RankCircuits.Cash.Proof.both ℝ _ q203 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q223 q203 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q203 q223)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.both ℝ _ q196 q198 q211 q218 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q195 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q197 _ _
       (@Eq.refl Bool true)) q14) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q430 := (fun (q47 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q48) => have q257 := (@RankCircuits.Cash.Proof.heqMul ℝ _
       (RankCircuits.Cash.Proof.node q248 q246) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q48 (RankCircuits.Cash.Proof.heqMul _ _ _ q47 q249) q256 :);
       have q265 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q239 q257 q264 :); have q289 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q265 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q288 :);
       have q300 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q226 q289 q299 :); have q330 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q300
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q84 rfl) q329 :); have q342 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q174 q330 q341 :);
       have q353 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q342 q352 :); have q362 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q353 (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q58 rfl) q361 :); have q393 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q362 q386 q392 :);
       have q394 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q393 (@RankCircuits.Cash.Proof.mulR ℝ _ _ q148 _ q325 q160 q390 q343 q345
       (@RankCircuits.Cash.Proof.aj ℝ q11 q325 q160)) :); have q405 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q394 q404 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q148 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q223 _ q148 _ _ q399
       (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q409 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q57 rfl) q405 q408 :);
       have q429 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q409 q428 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q416 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q396 _ _ (@Eq.refl Bool true)) q14) :); (RankCircuits.Cash.Proof.hfalse q429 :) :); have q523 := (fun (q431 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
       (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q75 q29) q246)) => have q440 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q432 q431 q439 :);
       have q454 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q440 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q453 :);
       have q464 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q226 q454 q463 :); have q478 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q464
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q84 rfl) q477 :); have q515 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q478 q511 q514 :);
       have q516 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q515 q352 :); have q517 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q516 (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q58 rfl) q361 :); have q518 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q517 q386 q392 :);
       have q519 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q58 rfl) q518 (@RankCircuits.Cash.Proof.mulR ℝ _ _ q148 _ q325 q160 q390 q343 q345
       (@RankCircuits.Cash.Proof.aj ℝ q11 q325 q160)) :); have q520 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q519 q404 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q148 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q223 _ q148 _ _ q399
       (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q521 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q57 rfl) q520 q408 :);
       have q522 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q521 q428 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q416 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q396 _ _ (@Eq.refl Bool true)) q14) :); (RankCircuits.Cash.Proof.hfalse q522 :) :); (Or.elim (Or.imp q34 q45 (And.right (And.right q46))) q430 q523 :)
     exact Classical.byContradiction q525)

/-- Near additivity on short bags. -/
theorem additive {s : Multiset ι} (h : s.card ≤ 2 * P.s.T) :
    |w.marg s - (s.map fun i => w.marg {i}).sum| ≤ 2 / (P.s.T : ℝ)^3 :=
  (w.linearize h).trans (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : ℝ := Nat.cast (Multiset.card s)
                             let q3 : ℝ := Nat.cast (Scale.T P.s)
                             let q4 := q3 ^ 4
                             have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q6 := q3 ^ 3
                             have q7 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                             have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q7
                             have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                             have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                             have q11 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                             have q12 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                             have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q10 q11) (Grains.Proof.head _ _ _ _ q12)
                             have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q12))
                             have q15 := Grains.Proof.pre_pos _ 3 _ q14 Grains.Proof.eps_pos
                             let q16 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             let q17 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                             have q18 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q17)
                             have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 (@Eq.refl Bool true)
                             have q20 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q4⁻¹)) q19
                             have q21 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 q2 q4) q20
                             let q22 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
                             have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q22) (@Eq.refl Bool true)
                             have q24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q16 2) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q6⁻¹)) q23
                             have q25 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 2 q6) q24
                             have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q22 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q27 := @RankCircuits.Cash.Proof.normNeg ℝ _ (2 / q6) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q22) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q22) q25 q26
                             have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q21 q27 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                             have q30 := Grains.Proof.pre_pos _ 4 _ q14 Grains.Proof.eps_pos
                             have q31 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q22 RankCircuits.Cash.Proof.eps q22 4 (@RankCircuits.Cash.Proof.epsR ℝ q16 q22)
                             have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q31 (@Eq.refl Bool true)
                             let q33 := RankCircuits.Cash.Proof.pre q2 1 q17
                             have q34 := RankCircuits.Cash.Proof.preR q3 _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q16 q33)
                             have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 (@Eq.refl Bool true)
                             have q36 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 q22)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 q33))
                             have q37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q35 q36
                             have q39 := @RankCircuits.Cash.Proof.epsL ℝ q16 RankCircuits.Cash.Proof.eps
                             have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q39) rfl
                             have q41 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q40
                             have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q39) rfl
                             have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q42
                             have q44 := RankCircuits.Cash.Proof.preL q3 _ _ _ 4 (@RankCircuits.Cash.Proof.epsL ℝ q16 q17)
                             have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                             have q46 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 q17)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q47 := Grains.Proof.invert _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q30 rfl) q45 q46
                             let q48 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                             have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q48) rfl
                             have q50 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q17 RankCircuits.Cash.Proof.eps q17 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q17)
                             have q51 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q17 q48 q33 4 q50
                             have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q51 (@Eq.refl Bool true)
                             have q53 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q52 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q55 := RankCircuits.Cash.Proof.preB q3 _ _ _ 4 3 (@RankCircuits.Cash.Proof.epsR ℝ q16 q22)
                             have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q55 rfl
                             have q57 := RankCircuits.Cash.Proof.preR q3 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q16 q48)
                             have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                             let q59 := RankCircuits.Cash.Proof.pre q3 7 q22
                             let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 q48)
                             have q61 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q59) q60
                             have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q56 q58 q61
                             have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q39) rfl
                             have q65 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q64
                             have q66 := RankCircuits.Cash.Proof.preL q3 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q16 q22)
                             have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                             have q68 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 q22)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q69 := Grains.Proof.invert _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q67 q68
                             have q70 := @RankCircuits.Cash.Proof.epsL ℝ q16 (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
                             have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q70 rfl
                             have q72 := RankCircuits.Cash.Proof.preB q3 _ _ _ 3 4 (@RankCircuits.Cash.Proof.epsR ℝ q16 q22)
                             have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q72 rfl
                             let q74 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
                             have q75 := @RankCircuits.Cash.Proof.ajs ℝ q16 q74 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q59)
                             have q76 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q73 q75
                             have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 1 q39) rfl
                             have q79 := RankCircuits.Cash.Proof.preL q3 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q16 q48)
                             have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                             have q81 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q78 q80 (@RankCircuits.Cash.Proof.aj ℝ q16 q74 q60)
                             have q83 := @RankCircuits.Cash.Rules.castNatMul ℝ q16 2 (Scale.T P.s)
                             have q84 := @RankCircuits.Cash.Proof.epsL ℝ q16 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)
                             have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q84 rfl
                             have q86 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q16 2) (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q85
                             have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q88 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q87
                             have q89 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
                             have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q83 q86) q88 q89
                             have q91 := @RankCircuits.Cash.Proof.sendCmp ℝ q16 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Multiset.card s) (2 * Scale.T P.s) h
                             have q93 := fun (q1 : ¬q2 / q4 ≤ 2 / q6) => have q29 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q28 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                               have q38 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q30 rfl) q37 :); have q54 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q38
                               (RankCircuits.Cash.Proof.heqMul _ _ _ q47 q53) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                               (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q63 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q54 (Grains.Proof.pos
                               (⟨1, 0, 0⟩) _ q15 rfl) q62 :); have q77 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q63 (RankCircuits.Cash.Proof.heqMul _ _ _ q69 q76)
                               (@RankCircuits.Cash.Proof.left0 ℝ _ _ q60 _ q74 _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q74 _ _ q74 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q59 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q74))
                               (@RankCircuits.Cash.Proof.aj ℝ _ q74 q60)) :); have q82 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q77 q81 :);
                               have q92 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q82 (RankCircuits.Cash.Proof.certify _ _ _ _ q90 q91) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                               (@Eq.refl Bool true)) q87 (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q92 :)
                             exact Classical.byContradiction q93))

omit [DecidableEq ι] in
theorem lip_many (s t : Multiset ι) (h : s.card + t.card ≤ P.s.T ^ 60) :
    |w.cost (s + t) - w.cost t| ≤ s.card * (P.s.M : ℝ)^24 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.card_cons] at h ⊢
    rw [← Multiset.singleton_add,add_assoc,add_comm _ (s+t)]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := w.cost (s + t + {i})
     let q3 := q2 - w.cost t
     let q4 := |q3|
     let q5 := Multiset.card s
     let q6 : ℝ := Nat.cast P.s.M
     let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q9 := |q3|
     have q10 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (w.cost t)
     let q11 := RankCircuits.Cash.Proof.pre (w.cost t) 1 RankCircuits.Cash.Proof.eps
     have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q13 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     let q14 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q10 q12) (@RankCircuits.Cash.Proof.ajs ℝ q8 q14 q15)
     let q17 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q18
     let q20 := RankCircuits.Cash.Proof.node q15 q14
     let q21 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
     have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q16 q19 (@RankCircuits.Cash.Proof.aj ℝ q8 q20 q21)
     have q24 := fun (q7 : q9 = q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q22 q7
     have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
     have q29 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q27 q28
     let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q31 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
     let q32 := RankCircuits.Cash.Proof.node q30 q31
     have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q16 q29) q19 (@RankCircuits.Cash.Proof.aj ℝ q8 q32 q21)
     have q35 := fun (q25 : q9 = -q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q33 q25
     have q36 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q3)
     let q38 := w.cost (s + t)
     let q39 := |q38 - w.cost t|
     have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q38) (RankCircuits.Cash.Proof.normNeg _ _ _ q10 q12) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q15)
     let q41 := RankCircuits.Cash.Proof.pre q38 1 RankCircuits.Cash.Proof.eps
     have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q43 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q42 q28
     let q44 := RankCircuits.Cash.Proof.pre q39 1 RankCircuits.Cash.Proof.eps
     let q45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44
     let q46 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41
     have q47 := @RankCircuits.Cash.Proof.aj ℝ q8 q30 (RankCircuits.Cash.Proof.node q46 q45)
     have q48 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q45 q46) q47
     have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q39) (RankCircuits.Cash.Proof.normNeg _ _ _ q40 q43) q48
     have q50 := @RankCircuits.Cash.Rules.abs_rule ℝ q8 (q38 - w.cost t)
     have q51 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q49 (And.left (And.right q50))
     have q52 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Nat.cast q5)
     have q53 := @RankCircuits.Cash.Proof.epsL ℝ q8 RankCircuits.Cash.Proof.eps
     have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q53) rfl
     have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) q54
     have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q53) rfl
     have q57 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q56
     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q53) rfl
     have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q57 q58
     have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 6 q53) rfl
     have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q60
     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 12 12 q53) rfl
     have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q61 q62
     have q64 := @RankCircuits.Cash.Proof.epsR ℝ q8 (RankCircuits.Cash.Proof.pre (Nat.cast q5) 1 RankCircuits.Cash.Proof.eps)
     have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 24 q64) rfl
     have q66 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q52 q63 q65
     have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q68 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44
     have q69 := @RankCircuits.Cash.Proof.normNeg ℝ _ q39 q45 q68 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q39) q67
     let q70 := RankCircuits.Cash.Proof.pre q6 24 (RankCircuits.Cash.Proof.pre (Nat.cast q5) 1 RankCircuits.Cash.Proof.eps)
     have q71 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q68
     have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q66 q69 q71
     have q74 := fun (q73 : ¬q5 + Multiset.card t ≤ Scale.T P.s ^ 60) => (by omega : False)
     have q75 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q72 (ih (Decidable.byContradiction q74))
     have q76 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q8 q5 1) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q52 (@RankCircuits.Cash.Proof.normNat ℝ _ 1) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
     let q77 := RankCircuits.Cash.Proof.pre q6 24 RankCircuits.Cash.Proof.eps
     have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q77) rfl
     have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q65 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q80 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q76 q63 q79
     have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q83 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77
     have q84 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q83 (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q70) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q81 q82 q28
     have q85 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q80 q84) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q87 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q68 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70) RankCircuits.Cash.Proof.z q68 q82 (@RankCircuits.Cash.Proof.azl ℝ q8 q68)
     have q88 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q87 (@RankCircuits.Cash.Proof.aj ℝ q8 q83 q68)
     let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17
     have q90 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q83 q68) q89
     have q92 := @RankCircuits.Cash.Proof.left1 ℝ _ q46 q45 q68 RankCircuits.Cash.Proof.z q46 q67 (@RankCircuits.Cash.Proof.azr ℝ q8 q46)
     let q93 := RankCircuits.Cash.Proof.node q83 q30
     have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q30 q83) q92 (@RankCircuits.Cash.Proof.aj ℝ q8 q93 q46)
     have q95 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q93 q46) q89
     let q97 := w.cost (s + t + {i}) - q38
     let q98 := |q97|
     have q99 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ q38 _ q46 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q38) q42)
       (@RankCircuits.Cash.Proof.ajs ℝ q8 q14 q46)
     have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q101 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q27 q28
     let q102 := RankCircuits.Cash.Proof.pre q98 1 RankCircuits.Cash.Proof.eps
     let q103 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102
     let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41
     have q105 := @RankCircuits.Cash.Proof.ajs ℝ q8 q103 (RankCircuits.Cash.Proof.node q104 q31)
     have q106 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q98) (RankCircuits.Cash.Proof.normNeg _ _ _ q99 q101) q105
     have q107 := @And.right (0 ≤ |q97|) (q97 ≤ |q97| ∧ -q97 ≤ |q97| ∧ (|q97| = q97 ∨ |q97| = -q97)) (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q97)
     have q108 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q106 (And.left q107)
     have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q110 := @RankCircuits.Cash.Proof.left1 ℝ _ q104 q31 q14 RankCircuits.Cash.Proof.z q104 q109 (@RankCircuits.Cash.Proof.azr ℝ q8 q104)
     have q111 := @RankCircuits.Cash.Proof.right1 ℝ _ q15 q14 (RankCircuits.Cash.Proof.node q104 q31) q104 (RankCircuits.Cash.Proof.node q15 q104) q110 (@RankCircuits.Cash.Proof.aj ℝ q8 q15 q104)
     have q112 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q15 q104) (RankCircuits.Cash.Proof.node q21 q103)
     have q113 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 (@RankCircuits.Cash.Proof.ajs ℝ q8 q103 q21) q112
     have q115 := @congrArg _ Prop _ _ (fun _a => _a ≤ Scale.T P.s ^ 60) (@Multiset.card_add ι s t)
     have q116 := lip w _ i (Eq.mpr (id q115) (Decidable.byContradiction q74))
     have q117 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q118 := @RankCircuits.Cash.Proof.normNeg ℝ _ q98 q103 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q102) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q98) q117
     have q119 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q102)
     have q120 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q63 q118 q119
     have q121 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q120 q116
     have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q123 q12 q28
     have q125 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q124 q100 q28
     have q126 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q125 q18 q28
     have q130 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q98 _ q103 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q98) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (RankCircuits.Cash.Proof.normNeg _ _ _ q99 q101) (@RankCircuits.Cash.Proof.both ℝ _ q104 q31 q46 q14 _ _ _ q42 q109 q28)) (@RankCircuits.Cash.Proof.ajs ℝ _ q103 _)) (And.left (And.right q107))
     have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q11) rfl
     have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q13) rfl
     have q133 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@RankCircuits.Cash.Proof.aj ℝ q8 q15 q14)
     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q17) (@Eq.refl Bool true)
     have q135 := @RankCircuits.Cash.Proof.mulL ℝ _ q32 q21 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q20 q89 (RankCircuits.Cash.Proof.node q20 q89) q133 q134 (@RankCircuits.Cash.Proof.aj ℝ q8 q20 q89)
     have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q11) rfl
     have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q13) rfl
     have q138 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q136 q137 (@RankCircuits.Cash.Proof.aj ℝ q8 q30 q31)
     have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q17) rfl
     have q140 := @RankCircuits.Cash.Proof.mulL ℝ _ q20 q89 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q32 q21 (RankCircuits.Cash.Proof.node q32 q21) q138 q139 (@RankCircuits.Cash.Proof.aj ℝ q8 q32 q21)
     have q144 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q39 _ q45 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q39) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (RankCircuits.Cash.Proof.normNeg _ _ _ q40 q43) (@RankCircuits.Cash.Proof.both ℝ _ q30 q46 q15 q104 _ _ _ q12 q100 q28)) (@RankCircuits.Cash.Proof.right1 ℝ _ q15 q104 q45 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q45 q104)
       (@RankCircuits.Cash.Proof.aj ℝ _ q15 _))) (And.left (And.right (And.right q50)))
     have q149 := fun (q1 : ¬q4 ≤ Nat.cast (q5 + 1) * q6 ^ 24) => have q86 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q85 (@RankCircuits.Cash.Proof.negLE ℝ _ q4 _ q1) :);
       have q91 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q75 q86 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q88 q90) :); have q96 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q51 q91
       (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q94 q95) :); have q128 := (fun (q37 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q20 q21)) =>
       have q114 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q108 q37 q113 :); have q122 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q114 q121 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q21 _
       (@RankCircuits.Cash.Proof.left0 ℝ _ q15 q104 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q15 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q104)) (@RankCircuits.Cash.Proof.left1 ℝ _ q21 q103 _ _ q21 q117 (@RankCircuits.Cash.Proof.azr ℝ _ q21))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q21)) :); have q127 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q96 q122 q126 :); (RankCircuits.Cash.Proof.hfalse q127 :) :);
       have q145 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q144 q91 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q89 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q15 _ q83 q68 _ q104 _
       (@RankCircuits.Cash.Proof.ajs ℝ _ q15 q83) (@RankCircuits.Cash.Proof.left1 ℝ _ q104 q45 q68 _ q104 q67 (@RankCircuits.Cash.Proof.azr ℝ q8 q104)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q104)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q89)) :);
       have q147 := (fun (q129 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q32 q21)) => have q141 := (RankCircuits.Cash.Proof.heqMul _ _ _
       (RankCircuits.Cash.Proof.heqMul _ _ _ q129 q135) q140 :); have q142 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q130 q141 (@RankCircuits.Cash.Proof.both ℝ _ _ q103 q32 q21 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q30 q31 _ q46 _
       (@RankCircuits.Cash.Proof.left1 ℝ _ q46 q14 q31 _ q46 q27 (@RankCircuits.Cash.Proof.azr ℝ q8 q46)) (@RankCircuits.Cash.Proof.aj ℝ _ q30 q46)) (@RankCircuits.Cash.Proof.ajs ℝ q8 q103 q21) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q143 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q142 q121 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q21 _ (@RankCircuits.Cash.Proof.left0 ℝ _ q30 q46 _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ q30 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q46)) (@RankCircuits.Cash.Proof.left1 ℝ _ q21 q103 _ _ q21 q117 (@RankCircuits.Cash.Proof.azr ℝ _ q21)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q21)) :);
       have q146 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q143 q145 (@RankCircuits.Cash.Proof.both ℝ _ _ q21 _ q89 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q46 _ q104 _ _ _
       (@RankCircuits.Cash.Proof.both ℝ _ _ q30 q83 q15 _ _ _ q81 q12 q28) q100 q28) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q17 _ _ (@Eq.refl Bool true)) q28) :); (RankCircuits.Cash.Proof.hfalse q146 :) :);
       (Or.elim (Or.imp q24 q35 (And.right (And.right q36))) q128 q147 :)
     exact Classical.byContradiction q149)

omit [DecidableEq ι] in
theorem lip_noise (b : Box P ι) (t : Multiset ι) (ht : t.card ≤ P.s.T ^ 33) :
    |w.cost (noise b + t) - w.cost t| ≤ (P.s.T : ℝ)^9 :=
  (w.lip_many _ _ (by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       let q2 := Multiset.card (noise b)
                       let q3 := Scale.T P.s
                       let q4 := q3 ^ 60
                       let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q6 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                       let q7 : ℝ := Nat.cast q3
                       have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                       have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
                       have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q6) rfl
                       have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q10
                       have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q6) rfl
                       have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
                       have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 1 q6) rfl
                       have q15 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q14
                       have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 7 7 q6) rfl
                       have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                       have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 14 1 q6) rfl
                       have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q18
                       have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 15 15 q6) rfl
                       have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                       have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 30 30 q6) rfl
                       have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                       have q24 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 60) q23
                       have q25 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q24 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q27 := RankCircuits.Cash.Proof.pre q7 60 RankCircuits.Cash.Proof.eps
                       have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q29 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                       have q30 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q28 q29
                       have q31 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q4) RankCircuits.Cash.Proof.eps) _ _ q25 q30
                       have q32 := @RankCircuits.Cash.Rules.castNatAdd ℝ q5 q2 (Multiset.card t)
                       have q33 := Eq.trans q32 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       let q34 : ℝ := Nat.cast q2
                       let q35 := RankCircuits.Cash.Proof.pre q34 1 RankCircuits.Cash.Proof.eps
                       let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                       let q37 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27
                       let q38 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q37
                       let q39 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card t)) 1 RankCircuits.Cash.Proof.eps
                       let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                       have q41 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q38 q36) q40
                       have q42 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q36 q38) q41
                       have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q33 q31 q42
                       have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 4 q6) rfl
                       have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q7 2 _ _ q9 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q7 _ _ _ 2 2 q6) rfl)) q45
                       have q47 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 8) q46
                       have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q49 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35
                       have q50 := @RankCircuits.Cash.Proof.normNeg ℝ _ q34 q36 q49 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q34) q48
                       let q51 := RankCircuits.Cash.Proof.pre q7 8 RankCircuits.Cash.Proof.eps
                       let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                       have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q47 q50 (@RankCircuits.Cash.Proof.aj ℝ q5 q52 q49)
                       have q54 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (q3 ^ 8) (@noise_bound P ι qi1 w b)
                       have q55 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q52
                       let q56 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q52
                       have q57 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.aj ℝ q5 q56 q37)
                       let q58 := RankCircuits.Cash.Proof.node q56 q37
                       have q59 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q57 q48 (@RankCircuits.Cash.Proof.azr ℝ q5 q58)
                       have q60 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q59 (@RankCircuits.Cash.Proof.aj ℝ q5 q58 q40)
                       have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 16 16 q6) rfl
                       have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q7 8 q52 _ q46 (@RankCircuits.Cash.Proof.mLeaf ℝ _ q51 q51 _ _ _ _
                         (@RankCircuits.Cash.Proof.preB ℝ _ q7 _ _ _ 8 8 q6) rfl)) q62
                       have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 32 1 q6) rfl
                       have q65 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q64
                       have q66 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 33) q65
                       have q67 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast (Multiset.card t))
                       have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q69 := RankCircuits.Cash.Proof.pre q7 33 RankCircuits.Cash.Proof.eps
                       have q70 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q69) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                       have q71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q66 (RankCircuits.Cash.Proof.normNeg _ _ _ q67 q68) q70
                       have q72 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Multiset.card t) (q3 ^ 33) ht
                       have q74 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                       have q75 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q74
                       have q76 := Grains.Proof.lower _ _ _ q75 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                       have q77 := Grains.Proof.lower _ _ _ q76 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q78 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q79 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q80 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q77 q78) (Grains.Proof.head _ _ _ _ q79)
                       have q81 := Grains.Proof.step _ _ _ q80 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q79)) 33 60 _ 27 _ _ (Grains.Proof.nil q7) rfl
                       have q82 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q77 q78) (Grains.Proof.head _ _ _ _ q79) 0 0 _ 27000000 q69 q27 q81 rfl
                       have q83 := Grains.Proof.step _ _ _ q77 q78 0 0 _ 1728000000 q69 q27 q82 rfl
                       have q84 := Grains.Proof.step _ _ _ q76 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 55296000000 q69 q27 q83 rfl
                       have q85 := Grains.Proof.step _ _ _ q75 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1769472000000 q69 q27 q84 rfl
                       have q86 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 1769472000000 q69 q27 q85 rfl
                       let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                       have q88 := Grains.Proof.repay 1000000 1769472000000 13 q69 q27 (RankCircuits.Cash.Proof.node q87 (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q69)) (Grains.Proof.b_one 1000000 rfl) q86 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q89 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                       have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q27) rfl
                       have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q69) rfl
                       let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q27
                       let q93 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q69
                       have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q91 (@RankCircuits.Cash.Proof.aj ℝ q5 q92 q93)
                       have q95 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q88 q89 q94
                       have q96 := Grains.Proof.step _ _ _ q80 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q79)) 8 60 _ 52 _ _ (Grains.Proof.nil q7) rfl
                       have q97 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q77 q78) (Grains.Proof.head _ _ _ _ q79) 0 0 _ 52000000 q51 q27 q96 rfl
                       have q98 := Grains.Proof.step _ _ _ q77 q78 0 0 _ 3328000000 q51 q27 q97 rfl
                       have q99 := Grains.Proof.step _ _ _ q76 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 106496000000 q51 q27 q98 rfl
                       have q100 := Grains.Proof.step _ _ _ q75 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3407872000000 q51 q27 q99 rfl
                       have q101 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q74 0 0 _ 3407872000000 q51 q27 q100 rfl
                       have q102 := Grains.Proof.repay 1000000 3407872000000 13 q51 q27 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q51) q87) (Grains.Proof.b_one 1000000 rfl) q101 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q87)
                       have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q51) rfl
                       let q104 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                       have q105 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q90 (@RankCircuits.Cash.Proof.aj ℝ q5 q104 q92)
                       have q106 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q102 q89 q105
                       have q107 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q27 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                       let q108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q27
                       have q109 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q107 (@RankCircuits.Cash.Proof.aj ℝ q5 q104 q108)
                       have q110 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q104 q108) q93
                       have q111 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q109 q110
                       have q112 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q95 q106 q111
                       have q113 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                       have q114 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q112 q113 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q93 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q104 q108 _ _ _
                         (@RankCircuits.Cash.Proof.ajs ℝ _ q104 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q108)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q93))
                       have q115 := Grains.Proof.lower _ _ _ q80 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q79))
                       have q116 := Grains.Proof.pre_pos _ 60 _ q115 Grains.Proof.eps_pos
                       have q117 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q116 rfl
                       have q118 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q114 q117 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q93 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q108 _ q87 _
                         (@RankCircuits.Cash.Proof.aLeaf ℝ _ q27 _ _ _ rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ q87)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q93))
                       have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q120 q121 q29
                       have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q124 := @RankCircuits.Cash.Proof.both ℝ _ q56 q37 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                         ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q104) q87 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q122 q123 q29
                       have q125 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q124 q119 q29
                       have q127 := fun (q1 : ¬q2 + Multiset.card t ≤ q4) => have q44 := (@RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) q4 (q2 + Multiset.card t) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                         have q61 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q43 q44) (RankCircuits.Cash.Proof.certify _ _ _ _ q53 q54) q60 :);
                         have q73 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q61 (RankCircuits.Cash.Proof.certify _ _ _ _ q71 q72) (@RankCircuits.Cash.Proof.both ℝ _ q58 q40 _ _ _ _ _
                         (@RankCircuits.Cash.Proof.aj ℝ _ q58 _) q68 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                         have q126 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q73 q118 q125 :); (RankCircuits.Cash.Proof.hfalse q126 :)
                       exact Classical.byContradiction q127))).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1
                                                                          let q2 : ℝ := Nat.cast (Multiset.card (noise b))
                                                                          let q3 : ℝ := Nat.cast P.s.M
                                                                          let q4 : ℝ := Nat.cast (Scale.T P.s)
                                                                          have q5 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                          have q6 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q5
                                                                          have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                          have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s)))))
                                                                          have q9 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s)))))
                                                                          have q10 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s)))))
                                                                          have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10)
                                                                          have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head q3 q4 1000000 _ (@Grains.Proof.tail _ q3 64 _ q10))
                                                                          have q13 := Grains.Proof.pre_pos _ 8 _ q12 Grains.Proof.eps_pos
                                                                          let q14 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q15 := @RankCircuits.Cash.Proof.epsL ℝ q14 RankCircuits.Cash.Proof.eps
                                                                          have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q15) rfl
                                                                          have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q16
                                                                          have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q15) rfl
                                                                          have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q3) q18
                                                                          have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q15) rfl
                                                                          have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                                                          have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q15) rfl
                                                                          have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                                                          have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q15) rfl
                                                                          have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                                                          let q26 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                                          have q27 := RankCircuits.Cash.Proof.preR q3 _ _ _ 24 (@RankCircuits.Cash.Proof.epsR ℝ q14 q26)
                                                                          have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 (@Eq.refl Bool true)
                                                                          have q29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) q25 q28
                                                                          have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q15) rfl
                                                                          have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q15) rfl
                                                                          have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q31
                                                                          have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q30
                                                                          have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q15) rfl
                                                                          have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q34
                                                                          have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 1 q15) rfl
                                                                          have q37 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) q36
                                                                          have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 (RankCircuits.Cash.Proof.pre q4 9 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q29 (RankCircuits.Cash.Proof.normNeg _ _ _ q37 q38) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                          have q41 := @RankCircuits.Cash.Proof.sendCmp ℝ q14 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Multiset.card (noise b)) (Scale.T P.s ^ 8)
                                                                            (@noise_bound P ι qi1 w b)
                                                                          have q42 := @RankCircuits.Cash.Rules.castNatPow ℝ q14 (Scale.T P.s) 8
                                                                          have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q44 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                                                                            (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) q43
                                                                          let q45 := RankCircuits.Cash.Proof.pre q4 8 RankCircuits.Cash.Proof.eps
                                                                          have q46 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                                                                          have q47 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q42 q35) q44 q46
                                                                          have q48 := Grains.Proof.pre_pos _ 24 _ q11 Grains.Proof.eps_pos
                                                                          have q49 := RankCircuits.Cash.Proof.preR q3 _ _ _ 24 (@RankCircuits.Cash.Proof.epsR ℝ q14 q45)
                                                                          have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                                                          have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                                                          have q52 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 24 q45)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                            (RankCircuits.Cash.Proof.pre q3 24 q26))
                                                                          have q53 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q50 q51 q52
                                                                          have q54 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q47 q41) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q53
                                                                          have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 1 q15) rfl
                                                                          have q57 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q50 q56 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                          have q59 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head q3 q4 1000000 _ (@Grains.Proof.tail _ q3 64 _ q10)) 0 1 _ 1 _ _ (Grains.Proof.nil q4) rfl
                                                                          let q60 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                                                          have q61 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10) 24 0 _ 999976 RankCircuits.Cash.Proof.eps q60 q59 rfl
                                                                          let q62 := RankCircuits.Cash.Proof.pre q3 24 RankCircuits.Cash.Proof.eps
                                                                          have q63 := Grains.Proof.step _ _ _ q8 q9 0 0 _ 63998464 q62 q60 q61 rfl
                                                                          have q64 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s))))) 0 0 _ 2047950848 q62 q60 q63 rfl
                                                                          have q65 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s)))) 0 0 _ 65534427136 q62 q60 q64 rfl
                                                                          have q66 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q5 0 0 _ 65534427136 q62 q60 q65 rfl
                                                                          let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                                                                          have q68 := Grains.Proof.repay 1000000 65534427136 13 q62 q60 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                            ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q62) q67) (Grains.Proof.b_one 1000000 rfl) q66 rfl
                                                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                          have q69 := @RankCircuits.Cash.Proof.hpos ℝ q14 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                          have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                            (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q62) rfl
                                                                          have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                            (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q60) rfl
                                                                          let q72 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62
                                                                          have q73 := @RankCircuits.Cash.Proof.aj ℝ q14 q72 (RankCircuits.Cash.Proof.leaf
                                                                            ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q60)
                                                                          have q74 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q71 q73
                                                                          have q75 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q68 q69 q74
                                                                          have q76 := Grains.Proof.pre_pos _ 1 _ q12 Grains.Proof.eps_pos
                                                                          have q77 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q76 rfl
                                                                          have q78 := @RankCircuits.Cash.Proof.aLeaf ℝ q14 q60 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                            (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                            (⟨1, 0, 0⟩) rfl
                                                                          have q79 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.aj ℝ q14 q72 q67)
                                                                          have q80 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q75 q77 q79
                                                                          have q82 := fun (q1 : ¬q2 * q3 ^ 24 ≤ q4 ^ 9) => have q40 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q39
                                                                            (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q55 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q40 q54
                                                                            (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                                            (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q58 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _
                                                                            (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q55 q57 :); have q81 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q58 q80
                                                                            (@RankCircuits.Cash.Proof.both ℝ _ _ _ q72 q67 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q62 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q60 _ _
                                                                            (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q81 :)
                                                                          exact Classical.byContradiction q82))

/-- Telescope along ray; endpoint noise costs small compared with k. -/
theorem telescope :
    |w.k * w.marg w.ray - w.cost (w.k • w.ray)| ≤ 2 * (P.s.T : ℝ)^9 := by
  rw [marg,expect_prod,Finset.expect_comm,Finset.mul_expect,
    ← Finset.expect_const (s := Finset.univ (α := Box P ι)) Finset.univ_nonempty
      (w.cost (w.k • w.ray)), ← Finset.expect_sub_distrib]
  apply abs_expect_bound; intro b
  simp only [back,add_assoc,← succ_nsmul]
  rw [expect_delta _ (fun n => w.cost (noise b + n • w.ray)),zero_smul]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := w.k • w.ray
   let q3 := w.cost (noise b + q2)
   let q4 := w.cost (noise b + 0)
   let q5 := w.cost q2
   let q6 := q3 - q4 - q5
   let q7 := |q6|
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q9 : ℝ := Nat.cast (Scale.T P.s)
   let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q12 := |q6|
   let q13 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q4) q14
   let q16 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   let q17 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   let q18 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q3) q15 (@RankCircuits.Cash.Proof.ajs ℝ q11 q17 q18)
   let q20 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q5) q21
   let q23 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   let q24 := RankCircuits.Cash.Proof.node q23 q17
   have q25 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q11 q17 q23) (@RankCircuits.Cash.Proof.aj ℝ q11 q18 q24)
   have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 q22 q25
   let q27 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
   have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q7) q28
   let q30 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   let q31 := RankCircuits.Cash.Proof.node q30 q24
   have q32 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q11 q24 q30) (@RankCircuits.Cash.Proof.aj ℝ q11 q18 q31)
   have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q26 q29 q32
   have q35 := fun (q10 : q12 = q6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q33 q10
   have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q38 := @RankCircuits.Cash.Proof.azl ℝ q11 RankCircuits.Cash.Proof.z
   have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q39 q40 q38
   have q42 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q37 q41 q38
   have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q26 q42) q29 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q30 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q30) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q45 := fun (q36 : q12 = -q6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q43 q36
   have q46 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q11 q6)
   have q48 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (w.cost 0)
   let q49 := RankCircuits.Cash.Proof.pre (w.cost 0) 1 RankCircuits.Cash.Proof.eps
   have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q52 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q48 q50) (@RankCircuits.Cash.Proof.aj ℝ q11 q51 q52)
   have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q14 q54 q38
   have q56 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q53 q55) (@RankCircuits.Cash.Proof.both ℝ _ q18 _ q51 q52 _ _ _ q37 q50 q38)
   let q57 := w.cost (noise b + 0) - w.cost 0
   let q58 := |q57|
   let q59 := RankCircuits.Cash.Proof.pre q58 1 RankCircuits.Cash.Proof.eps
   let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   have q61 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q51 q60) q52
   have q62 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q11 q60 q51) q61
   have q63 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q58) q56 q62
   let q64 := |q57|
   let q65 := -q57
   have q66 := @And.right (0 ≤ q64) (q57 ≤ q64 ∧ q65 ≤ q64 ∧ (q64 = q57 ∨ q64 = q65)) (@RankCircuits.Cash.Rules.abs_rule ℝ q11 q57)
   have q67 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q63 (And.left (And.right q66))
   have q68 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q11) (RankCircuits.Cash.Proof.normNeg _ _ _ q48 q50) (@RankCircuits.Cash.Proof.azl ℝ q11 q52)
   have q69 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q68 (@zero P ι qi1 w)
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q49) rfl
   have q71 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q67 (RankCircuits.Cash.Proof.heqMul _ _ _ q69 q70) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q52 _ _ _ q54 (@RankCircuits.Cash.Proof.azr ℝ _ _))
   have q72 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 1 q72) rfl
   have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q9 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q9)) q73
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 2 q72) rfl
   have q76 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q74 q75
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 4 4 q72) rfl
   have q78 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q76 q77
   have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 8 1 q72) rfl
   have q80 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q9) q79
   let q81 := RankCircuits.Cash.Proof.pre q9 9 RankCircuits.Cash.Proof.eps
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q81) rfl
   have q83 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q11 2) q80 q82
   have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q81 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q85 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q83 q84) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q87 := q3 - q5
   have q88 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q11 q87)
   have q89 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q24 _
     (@RankCircuits.Cash.Proof.normSub ℝ _ q3 q5 q17 q23 q24 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q3) q22 (@RankCircuits.Cash.Proof.ajs ℝ q11 q17 q23)) q41) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (And.left q88)
   have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q91 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q90 q38
   have q92 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q91 (@RankCircuits.Cash.Proof.azr ℝ q11 q30)
   have q93 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q92 (@RankCircuits.Cash.Proof.aj ℝ q11 q18 q30)
   let q94 := |q87|
   let q95 := RankCircuits.Cash.Proof.pre q94 1 RankCircuits.Cash.Proof.eps
   let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q95
   have q97 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q18 q30) q96
   let q99 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q81
   have q100 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q28 (@RankCircuits.Cash.Proof.azr ℝ q11 q99)
   have q101 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q100 (@RankCircuits.Cash.Proof.aj ℝ q11 q18 q99)
   have q102 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q18 q99) q96
   have q103 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q101 q102
   have q106 := @LinearOrderedCommMonoidWithZero.toIsBotZeroClass ℕ Nat.instLinearOrderedCommMonoidWithZero
   have q107 := of_eq_true (eq_true (@zero_le _ _ _ q106 (Scale.T P.s ^ 33)))
   have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q109 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59
   have q110 := @RankCircuits.Cash.Proof.normNeg ℝ _ q58 q60 q109 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q58) q108
   let q111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81
   have q112 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q80 q110 (@RankCircuits.Cash.Proof.aj ℝ q11 q111 q109)
   have q113 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q112 (@lip_noise P ι qi1 w b 0 q107)
   have q114 := @RankCircuits.Cash.Proof.aLeaf ℝ q11 q81 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q108 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   have q116 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81) q96
   have q117 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q115 q116
   have q119 := lip_noise w b _ (ray_bound _ (@le_rfl ℕ Nat.instPreorder w.k))
   have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q121 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q95
   have q122 := @RankCircuits.Cash.Proof.normNeg ℝ _ q94 q96 q121 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q94) q120
   have q123 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q80 q122 (@RankCircuits.Cash.Proof.aj ℝ q11 q111 q121)
   have q124 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q123 q119
   let q128 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
   let q129 := RankCircuits.Cash.Proof.node q30 q128
   have q130 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q94) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q128 q24 (@RankCircuits.Cash.Proof.normNeg ℝ _ q87 q24 q128
     (@RankCircuits.Cash.Proof.normSub ℝ _ q3 q5 q17 q23 q24 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q3) q22 (@RankCircuits.Cash.Proof.ajs ℝ q11 q17 q23)) q41) q91) (@RankCircuits.Cash.Proof.ajs ℝ q11 q96 q24)
   have q131 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q130 (And.left (And.right q88))
   have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q13) rfl
   have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q27) (@Eq.refl Bool true)
   have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q20) rfl
   have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q16) rfl
   have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@RankCircuits.Cash.Proof.aj ℝ q11 q23 q17)
   have q137 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27) q24
   have q138 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q133 q136 q137
   have q139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q132 q138 (@RankCircuits.Cash.Proof.aj ℝ _ q18 _)
   have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q13) rfl
   have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q27) rfl
   have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q20) rfl
   have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q16) rfl
   have q144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q143 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q145 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q141 q144 (@RankCircuits.Cash.Proof.aj ℝ q11 q30 q128)
   have q146 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q140 q145 (@RankCircuits.Cash.Proof.aj ℝ q11 q51 q129)
   have q150 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q58 q57 q60 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q58) (RankCircuits.Cash.Proof.normNeg _ _ _ q53 q55)
     (@RankCircuits.Cash.Proof.right0 ℝ _ q18 _ q60 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q60 q18) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) (And.left q66)
   have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q49) rfl
   have q152 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q69 q70) q151
   have q153 := @RankCircuits.Cash.Proof.azr ℝ q11 (RankCircuits.Cash.Proof.node q18 q60)
   have q154 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q150 q152 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q50 q153)
   have q160 := fun (q1 : ¬q7 ≤ 2 * q9 ^ 9) => have q86 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q85 (@RankCircuits.Cash.Proof.negLE ℝ _ q7 _ q1) :); have q126 := (fun
     (q47 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q18 q31)) => have q98 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q89 q47 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q93 q97) :);
     have q104 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q86 q98 q103 :); have q105 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q71 q104
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q96 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q51 q60 q18 q99 _ _ _ q14 (@RankCircuits.Cash.Proof.ajs ℝ _ q60 q99) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q96)) :);
     have q118 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q105 q113 q117 :); have q125 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q118 q124
     (@RankCircuits.Cash.Proof.both ℝ _ _ q96 q111 q121 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q81 _ _ rfl) q120 q38) :); (RankCircuits.Cash.Proof.hfalse q125 :) :); have q158 := (fun
     (q127 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q51 q129)) => have q147 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q127 q139) q146 :);
     have q148 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q131 q147 (@RankCircuits.Cash.Proof.left0 ℝ _ q24 q96 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q51 q129 q24 q30 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q30 q128 q24 _ q30 q41
     (@RankCircuits.Cash.Proof.azr ℝ q11 q30)) (@RankCircuits.Cash.Proof.aj ℝ _ q51 q30)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q96)) :); have q149 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q86 q148
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q96 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q51 q30 _ q99 _ q100 (@RankCircuits.Cash.Proof.aj ℝ _ q51 q99)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q96)) :);
     have q155 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q149 q154 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q96 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q51 q99 q18 q60 _ _ _ q14
     (@RankCircuits.Cash.Proof.aj ℝ _ q99 q60) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q96)) :); have q156 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q155 q113 q117 :);
     have q157 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q156 q124 (@RankCircuits.Cash.Proof.both ℝ _ _ q96 q111 q121 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q81 _ _ (@Eq.refl Bool true)) q120 q38) :);
     (RankCircuits.Cash.Proof.hfalse q157 :) :); (Or.elim (Or.imp q35 q45 (And.right (And.right q46))) q126 q158 :)
   exact Classical.byContradiction q160)

set_option maxHeartbeats 4000000 in
/-- The linear prediction over the full run. -/
theorem batch :
    |w.k * (w.ray.map fun i => w.marg {i}).sum - w.cost (w.k • w.ray)| ≤
      w.k / (P.s.T : ℝ)^2 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 : ℝ := Nat.cast w.k
   let q3 := Multiset.sum (Multiset.map (fun i => marg w {i}) w.ray)
   let q4 := w.cost (w.k • w.ray)
   let q5 := q2 * q3 - q4
   let q6 := |q5|
   let q7 : ℝ := Nat.cast (Scale.T P.s)
   let q8 := q7 ^ 2
   let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q11 := |q5|
   let q12 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q13 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q12)
   have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 (@Eq.refl Bool true)
   have q15 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q14
   let q16 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q4) q17
   let q19 := RankCircuits.Cash.Proof.pre q2 1 q12
   let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   let q21 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q15 q18 (@RankCircuits.Cash.Proof.aj ℝ q10 q20 q21)
   let q23 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q6) q24
   let q26 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   let q27 := RankCircuits.Cash.Proof.node q20 q26
   have q28 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q20 q26) (@RankCircuits.Cash.Proof.aj ℝ q10 q27 q21)
   have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q22 q25 q28
   have q31 := fun (q9 : q11 = q5) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q29 q9
   have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q35 := @RankCircuits.Cash.Proof.azl ℝ q10 RankCircuits.Cash.Proof.z
   have q36 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q34 q35
   let q37 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   let q38 := RankCircuits.Cash.Proof.node q37 q26
   let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q40 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q37 q26) (@RankCircuits.Cash.Proof.aj ℝ q10 q38 q39)
   have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q36) q25 q40
   have q43 := fun (q32 : q11 = -q5) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q41 q32
   have q44 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q10 q5)
   have q46 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q47 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q46
   have q48 := Grains.Proof.lower _ _ _ q47 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q49 := Grains.Proof.lower _ _ _ q48 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q50 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q51 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q52 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q49 q50) (Grains.Proof.head _ _ _ _ q51)
   have q53 := Grains.Proof.lower _ _ _ q52 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q51))
   have q54 := Grains.Proof.pre_pos _ 10 _ q53 Grains.Proof.eps_pos
   let q55 := marg w w.ray
   let q56 := RankCircuits.Cash.Proof.pre q55 1 RankCircuits.Cash.Proof.eps
   have q57 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q56)
   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
   have q59 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q55) q58
   have q60 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q59 q18 (@RankCircuits.Cash.Proof.aj ℝ _ _ q21)
   let q61 := RankCircuits.Cash.Proof.pre q2 1 q56
   have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q62 q34 q35
   have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q65 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q61
   let q66 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q61
   have q67 := @RankCircuits.Cash.Proof.both ℝ _ q65 q39 q66 q21 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q64 q17 q35
   have q68 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q60 q63) q67
   let q69 := q2 * q55 - q4
   let q70 := |q69|
   let q71 := RankCircuits.Cash.Proof.pre q70 1 RankCircuits.Cash.Proof.eps
   let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71
   have q73 := @RankCircuits.Cash.Proof.aj ℝ q10 q66 (RankCircuits.Cash.Proof.node q21 q72)
   have q74 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q72 q21) q73
   have q75 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q70) q68 q74
   let q76 := |q69|
   let q77 := -q69
   have q78 := @And.right (0 ≤ q76) (q69 ≤ q76 ∧ q77 ≤ q76 ∧ (q76 = q69 ∨ q76 = q77)) (@RankCircuits.Cash.Rules.abs_rule ℝ q10 q69)
   have q79 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q75 (And.left (And.right q78))
   have q80 := @RankCircuits.Cash.Proof.epsL ℝ q10 RankCircuits.Cash.Proof.eps
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q80) rfl
   have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q7 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q7)) q81
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q80) rfl
   have q84 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q83
   have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 4 q80) rfl
   have q86 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q85
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 8 1 q80) rfl
   have q88 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q86 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) q87
   have q89 := @RankCircuits.Cash.Proof.epsL ℝ q10 (RankCircuits.Cash.Proof.pre q7 9 RankCircuits.Cash.Proof.eps)
   have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q89 rfl
   have q91 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 2) q88 q90
   have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q93 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71
   have q94 := @RankCircuits.Cash.Proof.normNeg ℝ _ q70 q72 q93 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q70) q92
   let q95 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 9 RankCircuits.Cash.Proof.eps)
   have q96 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q91 q94 (@RankCircuits.Cash.Proof.aj ℝ q10 q95 q93)
   have q97 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q96 (@telescope P ι qi1 w qi2)
   have q98 := @RankCircuits.Cash.Proof.left1 ℝ _ q21 q72 q93 RankCircuits.Cash.Proof.z q21 q92 (@RankCircuits.Cash.Proof.azr ℝ q10 q21)
   have q99 := @RankCircuits.Cash.Proof.left1 ℝ _ q66 (RankCircuits.Cash.Proof.node q21 q72) q93 q21 (RankCircuits.Cash.Proof.node q66 q21) q98 (@RankCircuits.Cash.Proof.aj ℝ q10 q66 q21)
   have q100 := @RankCircuits.Cash.Proof.aj ℝ q10 q95 (RankCircuits.Cash.Proof.node q66 q21)
   have q101 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q99 q100
   have q102 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q79 q97 q101
   have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q105 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   have q106 := @RankCircuits.Cash.Proof.normNeg ℝ _ q3 q104 q105 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q103
   let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   have q108 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q55) q106 (@RankCircuits.Cash.Proof.ajs ℝ q10 q107 q105)
   have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56
   have q112 := @RankCircuits.Cash.Proof.both ℝ _ q105 q107 q104 q111 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q109 q110 q35
   let q113 := q55 - q3
   let q114 := |q113|
   let q115 := RankCircuits.Cash.Proof.pre q114 1 RankCircuits.Cash.Proof.eps
   let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q115
   have q117 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q104 q116) q111
   have q118 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q116 q104) q117
   have q119 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q114) (RankCircuits.Cash.Proof.normNeg _ _ _ q108 q112) q118
   let q120 := |q113|
   let q121 := -q113
   have q122 := @And.right (0 ≤ q120) (q113 ≤ q120 ∧ q121 ≤ q120 ∧ (q120 = q113 ∨ q120 = q121)) (@RankCircuits.Cash.Rules.abs_rule ℝ q10 q113)
   have q123 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q119 (And.left q122)
   have q124 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) q35) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q10 w.k)
   have q125 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q12 RankCircuits.Cash.Proof.eps q12 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q12)
   have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 (@Eq.refl Bool true)
   have q127 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q115 RankCircuits.Cash.Proof.eps q115 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q115)
   have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 (@Eq.refl Bool true)
   let q129 := RankCircuits.Cash.Proof.pre q2 1 q115
   let q130 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q129
   have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q128 (@RankCircuits.Cash.Proof.ajs ℝ q10 q20 q130)
   have q132 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q56)
   have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q132 rfl
   let q134 := RankCircuits.Cash.Proof.node q130 q20
   have q135 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q133 (@RankCircuits.Cash.Proof.aj ℝ q10 q134 q65)
   have q136 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q123 q124 q135
   have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q16) rfl
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q19) rfl
   have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q23) (@Eq.refl Bool true)
   let q140 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   have q141 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q138 q139 (@RankCircuits.Cash.Proof.aj ℝ q10 q37 q140)
   have q142 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q37 q140) q39
   have q143 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q141 q137 q142
   have q144 := @RankCircuits.Cash.Proof.left1 ℝ _ q130 q20 q37 RankCircuits.Cash.Proof.z q130 q33 (@RankCircuits.Cash.Proof.azr ℝ q10 q130)
   let q145 := RankCircuits.Cash.Proof.node q130 q140
   have q146 := @RankCircuits.Cash.Proof.right0 ℝ _ q37 q140 q134 q130 q145 q144 (@RankCircuits.Cash.Proof.aj ℝ q10 q130 q140)
   let q147 := RankCircuits.Cash.Proof.node q65 q39
   have q148 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q146 (@RankCircuits.Cash.Proof.aj ℝ q10 q65 q39) (@RankCircuits.Cash.Proof.aj ℝ q10 q145 q147)
   have q151 := Grains.Proof.pre_pos _ 1 _ q53 Grains.Proof.eps_pos
   have q152 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q129 RankCircuits.Cash.Proof.eps q129 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q129)
   have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q152 (@Eq.refl Bool true)
   have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 9 1 q80) rfl
   have q155 := RankCircuits.Cash.Proof.preR q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q23)
   have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
   let q157 := RankCircuits.Cash.Proof.pre q7 10 RankCircuits.Cash.Proof.eps
   let q158 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q157
   let q159 := RankCircuits.Cash.Proof.pre q7 1 q23
   let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159
   have q161 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q156 (@RankCircuits.Cash.Proof.ajs ℝ q10 q158 q160)
   let q162 := RankCircuits.Cash.Proof.pre q7 1 q129
   let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
   have q164 := @RankCircuits.Cash.Proof.ajs ℝ q10 q163 (RankCircuits.Cash.Proof.node q160 q158)
   have q165 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q153 q161 q164
   have q167 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q61 RankCircuits.Cash.Proof.eps q61 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q61)
   have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q167 (@Eq.refl Bool true)
   have q169 := RankCircuits.Cash.Proof.preR q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q16)
   have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q169 rfl
   let q171 := RankCircuits.Cash.Proof.pre q7 1 q61
   let q172 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q171
   let q173 := RankCircuits.Cash.Proof.pre q7 1 q16
   let q174 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q173
   have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q170 (@RankCircuits.Cash.Proof.ajs ℝ q10 q172 q174)
   have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q175 (@RankCircuits.Cash.Proof.aj ℝ _ q158 _)
   have q177 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q102 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q151 rfl) q176
   have q178 := Grains.Proof.pre_pos _ 2 _ q53 Grains.Proof.eps_pos
   have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q103 q179 q35
   have q181 := @RankCircuits.Cash.Proof.normNeg ℝ _ q121 (RankCircuits.Cash.Proof.node q104 q111) (RankCircuits.Cash.Proof.node q105 q107) (RankCircuits.Cash.Proof.normNeg _ _ _ q108 q112) q180
   have q182 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q105 q116) q107
   have q183 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q116 q105) q182
   have q184 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q114) q181 q183
   have q185 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q184 (And.left (And.right q122))
   let q186 := RankCircuits.Cash.Proof.pre q8⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q187 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q186)
   have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q187 (@Eq.refl Bool true)
   have q189 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q8⁻¹)) q188
   have q190 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q10 q2 q8) q189
   let q191 := RankCircuits.Cash.Proof.pre q2 1 q186
   have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q191 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q193 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q190 q192) (@RankCircuits.Cash.Proof.aj ℝ _ q140 _)
   have q195 := RankCircuits.Cash.Proof.preR q7 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q23)
   have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q195 rfl
   have q197 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q191 RankCircuits.Cash.Proof.eps q191 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q191)
   have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q197 (@Eq.refl Bool true)
   let q199 := RankCircuits.Cash.Proof.pre q7 2 q23
   let q200 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q199
   have q201 := @RankCircuits.Cash.Proof.aj ℝ q10 q200 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q7 2 q191))
   have q202 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q196 q198 q201
   let q204 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q204) rfl
   have q206 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q186 RankCircuits.Cash.Proof.eps q186 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q186)
   have q207 := @RankCircuits.Cash.Proof.preL ℝ _ q7 q186 q204 q191 2 q206
   have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q207 (@Eq.refl Bool true)
   have q209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q208 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q210 := RankCircuits.Cash.Proof.preL q7 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q10 q186)
   have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q210 rfl
   have q212 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 2 q186)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q213 := Grains.Proof.invert _ _ _ _ _ q82 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q8⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q178 rfl) q211 q212
   have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q7 q12 q23 _ 2 (@RankCircuits.Cash.Proof.preR ℝ _ q6 q12 _ q12 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q12))) rfl
   let q217 := RankCircuits.Cash.Proof.pre q6 1 q12
   let q218 := RankCircuits.Cash.Proof.pre q7 2 q217
   let q219 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q218
   have q220 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q216 q215 (@RankCircuits.Cash.Proof.aj ℝ q10 q219 q20)
   have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q127 rfl
   have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q7 q115 q23 _ 2 (@RankCircuits.Cash.Proof.preR ℝ _ q6 q115 _ q115 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q115))) rfl
   let q223 := RankCircuits.Cash.Proof.pre q6 1 q115
   let q224 := RankCircuits.Cash.Proof.pre q7 2 q223
   let q225 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q224
   let q226 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q129
   have q227 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q222 q221 (@RankCircuits.Cash.Proof.aj ℝ q10 q225 q226)
   have q228 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q220 q227 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q132 rfl
   have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q7 q56 q23 _ 2 (@RankCircuits.Cash.Proof.preR ℝ _ q6 q56 _ q56 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q56))) rfl
   let q231 := RankCircuits.Cash.Proof.pre q6 1 q56
   let q232 := RankCircuits.Cash.Proof.pre q7 2 q231
   let q233 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q232
   have q234 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q230 q229 (@RankCircuits.Cash.Proof.ajs ℝ q10 q233 q65)
   have q235 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q228 q234 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q237 := @RankCircuits.Cash.Proof.left1 ℝ _ q219 q20 q37 RankCircuits.Cash.Proof.z q219 q33 (@RankCircuits.Cash.Proof.azr ℝ q10 q219)
   let q238 := RankCircuits.Cash.Proof.node q225 q226
   have q239 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q237 (@RankCircuits.Cash.Proof.aj ℝ q10 q238 q219)
   let q240 := RankCircuits.Cash.Proof.node q238 q219
   have q241 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q239 (@RankCircuits.Cash.Proof.aj ℝ q10 q240 q140)
   let q242 := RankCircuits.Cash.Proof.node q65 q233
   have q243 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q240 q140) (RankCircuits.Cash.Proof.node q242 q39)
   have q244 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q241 (@RankCircuits.Cash.Proof.aj ℝ q10 q242 q39) q243
   have q246 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q10) q35
   have q247 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q6) q246 (@RankCircuits.Cash.Proof.azr ℝ q10 q140)
   have q248 := And.left (@RankCircuits.Cash.Rules.abs_rule ℝ q10 q5)
   have q249 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q247 q248
   have q250 := RankCircuits.Cash.Proof.preR q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q56)
   have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q250 rfl
   have q252 := RankCircuits.Cash.Proof.preR q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q12)
   have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q252 rfl
   have q254 := RankCircuits.Cash.Proof.preR q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q115)
   have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q254 rfl
   let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q217
   let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q223
   have q258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q253 q255 (@RankCircuits.Cash.Proof.aj ℝ q10 q256 q257)
   have q259 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q256 q257) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q231)
   have q260 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q251 q259
   have q261 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q123 q249 q260
   have q262 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q217 RankCircuits.Cash.Proof.eps q217 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q217)
   have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q262 (@Eq.refl Bool true)
   have q264 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q223 RankCircuits.Cash.Proof.eps q223 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q223)
   have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q264 (@Eq.refl Bool true)
   let q266 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q218
   have q267 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q263 q265 (@RankCircuits.Cash.Proof.ajs ℝ q10 q266 q225)
   have q268 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q231 RankCircuits.Cash.Proof.eps q231 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q231)
   have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q268 (@Eq.refl Bool true)
   let q270 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q232
   have q271 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q225 q266) q270
   have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q267 q269 q271
   have q273 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q261 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q178 rfl) q272
   have q274 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q218 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q275 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q224 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q276 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q224
   have q277 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q275 (@RankCircuits.Cash.Proof.aj ℝ q10 q276 q226)
   let q278 := RankCircuits.Cash.Proof.node q276 q226
   have q279 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q277 q274 (@RankCircuits.Cash.Proof.azr ℝ q10 q278)
   have q280 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q279 (@RankCircuits.Cash.Proof.aj ℝ q10 q278 q140)
   have q281 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q232 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q282 := @RankCircuits.Cash.Proof.left1 ℝ _ q65 q233 q270 RankCircuits.Cash.Proof.z q65 q281 (@RankCircuits.Cash.Proof.azr ℝ q10 q65)
   have q283 := @RankCircuits.Cash.Proof.left0 ℝ _ q242 q39 q270 q65 q147 q282 (@RankCircuits.Cash.Proof.aj ℝ q10 q65 q39)
   have q284 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q278 q140) q147
   have q285 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q280 q283 q284
   have q287 := Grains.Proof.pre_pos _ 3 _ q53 Grains.Proof.eps_pos
   have q288 := RankCircuits.Cash.Proof.preB q7 _ _ _ 2 3 (@RankCircuits.Cash.Proof.epsR ℝ q10 q223)
   have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q288 rfl
   have q290 := RankCircuits.Cash.Proof.preR q7 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q10 q129)
   have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q290 rfl
   let q292 := RankCircuits.Cash.Proof.pre q7 5 q223
   let q293 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q292
   let q294 := RankCircuits.Cash.Proof.pre q7 3 q129
   let q295 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q294
   have q296 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q289 q291 (@RankCircuits.Cash.Proof.ajs ℝ q10 q293 q295)
   have q297 := RankCircuits.Cash.Proof.preR q7 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q10 q23)
   have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q297 rfl
   let q299 := RankCircuits.Cash.Proof.node q295 q293
   let q300 := RankCircuits.Cash.Proof.pre q7 3 q23
   let q301 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q300
   have q302 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q296 q298 (@RankCircuits.Cash.Proof.ajs ℝ q10 q299 q301)
   have q303 := RankCircuits.Cash.Proof.preR q7 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q10 q61)
   have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q303 rfl
   have q305 := RankCircuits.Cash.Proof.preR q7 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q10 q16)
   have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q305 rfl
   let q307 := RankCircuits.Cash.Proof.pre q7 3 q61
   let q308 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307
   let q309 := RankCircuits.Cash.Proof.pre q7 3 q16
   let q310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q309
   have q311 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q304 q306 (@RankCircuits.Cash.Proof.ajs ℝ q10 q308 q310)
   let q312 := RankCircuits.Cash.Proof.node q301 q299
   let q313 := RankCircuits.Cash.Proof.node q310 q308
   have q314 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q302 q311 (@RankCircuits.Cash.Proof.aj ℝ q10 q312 q313)
   have q316 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q317 := q7 ^ 3
   let q318 := RankCircuits.Cash.Proof.pre q317⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q318) (@Eq.refl Bool true)
   have q320 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 2) (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q317⁻¹)) q319
   have q321 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q10 2 q317) q320
   have q322 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q323 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q115
   have q324 := @RankCircuits.Cash.Proof.normNeg ℝ _ q114 q116 q323 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q114) q322
   have q325 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q318) q323
   have q326 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q321 q324 q325
   have q327 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q326 (additive w (@size P ι qi1 w))
   have q328 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q318 RankCircuits.Cash.Proof.eps q318 3 (@RankCircuits.Cash.Proof.epsR ℝ q10 q318)
   have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q328 (@Eq.refl Bool true)
   have q330 := RankCircuits.Cash.Proof.preR q7 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q10 q115)
   have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q330 rfl
   let q332 := RankCircuits.Cash.Proof.pre q7 3 q318
   have q333 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q332) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q7 3 q115))
   have q334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q329 q331 q333
   have q335 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q327 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q287 rfl) q334
   have q336 := RankCircuits.Cash.Proof.preL q7 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q10 q318)
   have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q336 rfl
   have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q80) rfl
   have q339 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q82 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) q338
   have q340 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q332) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q341 := Grains.Proof.invert _ _ _ _ _ q339 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q317⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q287 rfl) q337 q340
   have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q80 rfl
   have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q332) (@Eq.refl Bool true)
   have q344 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q332)
   have q345 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q342 q343 q344
   have q346 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q335 (RankCircuits.Cash.Proof.heqMul _ _ _ q341 q345) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q332 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
   have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q23) rfl
   have q348 := @RankCircuits.Cash.Proof.preL ℝ _ q6 RankCircuits.Cash.Proof.eps q115 q115 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q115)
   have q349 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q23 q115 q223 3 q348
   have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q349 (@Eq.refl Bool true)
   let q351 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q23
   have q352 := @RankCircuits.Cash.Proof.ajs ℝ q10 q351 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q7 3 q223))
   have q353 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q347 q350 q352
   have q354 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q249 q346 q353
   have q355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q195 rfl
   have q356 := RankCircuits.Cash.Proof.preB q7 _ _ _ 3 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q223)
   have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q356 rfl
   let q358 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q292
   let q359 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q199
   have q360 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q357 q355 (@RankCircuits.Cash.Proof.ajs ℝ q10 q358 q359)
   have q361 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q354 (Grains.Proof.pos (⟨2, 0, 0⟩) _ q178 rfl) q360
   have q362 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q292 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q363 := @RankCircuits.Cash.Proof.left1 ℝ _ q295 q293 q358 RankCircuits.Cash.Proof.z q295 q362 (@RankCircuits.Cash.Proof.azr ℝ q10 q295)
   let q364 := RankCircuits.Cash.Proof.node q359 q295
   have q365 := @RankCircuits.Cash.Proof.right1 ℝ _ q359 q358 q299 q295 q364 q363 (@RankCircuits.Cash.Proof.aj ℝ q10 q359 q295)
   have q366 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q365 (@RankCircuits.Cash.Proof.aj ℝ q10 q301 q364)
   let q367 := RankCircuits.Cash.Proof.node q301 q364
   have q368 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q366 (@RankCircuits.Cash.Proof.aj ℝ q10 q367 q313)
   have q370 := RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q23)
   have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q370 rfl
   have q372 := @RankCircuits.Cash.Proof.preB ℝ _ q7 RankCircuits.Cash.Proof.eps q129 q129 2 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q129)
   have q373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q372 (@Eq.refl Bool true)
   have q374 := @RankCircuits.Cash.Proof.preL ℝ _ q7 RankCircuits.Cash.Proof.eps q23 q23 2 (@RankCircuits.Cash.Proof.epsL ℝ q10 q23)
   have q375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q374 (@Eq.refl Bool true)
   let q376 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q162
   let q377 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q23
   let q378 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 2 RankCircuits.Cash.Proof.eps)
   have q379 := @RankCircuits.Cash.Proof.mulR ℝ _ q376 q377 q378 q295 q359 q364 q373 q375 (@RankCircuits.Cash.Proof.ajs ℝ q10 q295 q359)
   have q380 := @RankCircuits.Cash.Proof.mulR ℝ _ q160 (RankCircuits.Cash.Proof.node q376 q377) q378 q301 q364 q367 q371 q379 (@RankCircuits.Cash.Proof.aj ℝ q10 q301 q364)
   have q381 := RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q16)
   have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q381 rfl
   have q383 := @RankCircuits.Cash.Proof.preB ℝ _ q7 RankCircuits.Cash.Proof.eps q61 q61 2 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q61)
   have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q383 (@Eq.refl Bool true)
   let q385 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q173
   let q386 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q171
   have q387 := @RankCircuits.Cash.Proof.mulR ℝ _ q385 q386 q378 q310 q308 q313 q382 q384 (@RankCircuits.Cash.Proof.aj ℝ q10 q310 q308)
   have q388 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q380 q387 (@RankCircuits.Cash.Proof.aj ℝ q10 q367 q313)
   have q391 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q392 := @RankCircuits.Cash.Proof.right0 ℝ _ q376 q377 q163 RankCircuits.Cash.Proof.z q377 q391 (@RankCircuits.Cash.Proof.azl ℝ q10 q377)
   have q393 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q159 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q394 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q157 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   let q395 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q159
   let q396 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q157
   have q397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q393 q394 (@RankCircuits.Cash.Proof.aj ℝ q10 q395 q396)
   have q398 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q395 q396) q377
   have q399 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q397 q392 q398
   have q401 := Grains.Proof.step _ _ _ q52 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q51)) 0 1 _ 1 _ _ (Grains.Proof.nil q7) rfl
   let q402 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
   have q403 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q49 q50) (Grains.Proof.head _ _ _ _ q51) 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q402 q401 rfl
   have q404 := Grains.Proof.step _ _ _ q49 q50 0 0 _ 64000000 RankCircuits.Cash.Proof.eps q402 q403 rfl
   have q405 := Grains.Proof.step _ _ _ q48 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048000000 RankCircuits.Cash.Proof.eps q402 q404 rfl
   have q406 := Grains.Proof.step _ _ _ q47 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q402 q405 rfl
   have q407 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q46 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps q402 q406 rfl
   let q408 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q402
   have q409 := Grains.Proof.repay 1000000 65536000000 13 RankCircuits.Cash.Proof.eps q402 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q408) (Grains.Proof.b_one 1000000 rfl) q407 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q410 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 6, 0⟩) q80 rfl
   have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q402) rfl
   have q413 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q402)
   have q414 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q411 q412 q413
   have q415 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q409 q410 q414
   have q416 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q151 rfl
   have q417 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ RankCircuits.Cash.Proof.eps) q408
   have q418 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q402 (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q419 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q418 q417
   have q420 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q415 q416 q419
   have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 12, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q159) (@Eq.refl Bool true)
   have q422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 24, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q157) rfl
   let q423 := RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q159
   let q424 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ q157
   have q425 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q421 q422 (@RankCircuits.Cash.Proof.aj ℝ q10 q423 q424)
   have q426 := RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q23)
   have q427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q426 rfl
   have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 10 1 q80) rfl
   let q429 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q199
   let q430 := RankCircuits.Cash.Proof.pre q7 11 RankCircuits.Cash.Proof.eps
   let q431 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q430
   have q432 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q427 q428 (@RankCircuits.Cash.Proof.aj ℝ q10 q429 q431)
   have q433 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q423 q424) (RankCircuits.Cash.Proof.node q429 q431)
   have q434 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q425 q432 q433
   have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 24, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q23) rfl
   have q436 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q155 rfl
   let q437 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ q23
   have q438 := @RankCircuits.Cash.Proof.ajs ℝ q10 q437 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q159)
   have q439 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q435 q436 q438
   have q440 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q159 (⟨0, 12, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   let q441 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q159
   have q442 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q440 (@RankCircuits.Cash.Proof.aj ℝ q10 q441 q424)
   let q443 := RankCircuits.Cash.Proof.node q431 q437
   have q444 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q431 q437) (@RankCircuits.Cash.Proof.aj ℝ q10 q429 q443)
   have q445 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q441 q424) (RankCircuits.Cash.Proof.node q429 q443)
   have q446 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q442 q444 q445
   have q447 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q434 q439 q446
   have q449 := @RankCircuits.Cash.Rules.castNatPow ℝ q10 (Scale.T P.s) 12
   have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 6 q80) rfl
   have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q80) rfl
   have q452 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q339 q451
   have q453 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q452 q450
   let q454 := RankCircuits.Cash.Proof.pre q7 12 RankCircuits.Cash.Proof.eps
   have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q454 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q456 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q449 q453) q455
   have q457 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) q456 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q458 := @RankCircuits.Cash.Proof.sendCmp ℝ q10 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Scale.T P.s ^ 12) w.k (@lo P ι qi1 w)
   have q459 := RankCircuits.Cash.Proof.certify _ _ _ _ q457 q458
   have q460 := Grains.Proof.pos (⟨4, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q461 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q454) rfl
   have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q204) rfl
   have q463 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q461 q462 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q464 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q459 q460 q463
   have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q250 rfl
   have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q252 rfl
   let q467 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q217
   have q468 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q466 q255 (@RankCircuits.Cash.Proof.aj ℝ q10 q467 q257)
   have q469 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q467 q257) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q231)
   have q470 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q468 q465 q469
   have q471 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q185 q249 q470
   have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q268 rfl
   have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q262 rfl
   let q474 := RankCircuits.Cash.Proof.node q225 q219
   have q475 := @RankCircuits.Cash.Proof.mulL ℝ _ q467 q257 q378 q219 q225 q474 q473 q265 (@RankCircuits.Cash.Proof.ajs ℝ q10 q219 q225)
   have q476 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q475 q472 (@RankCircuits.Cash.Proof.aj ℝ q10 q474 q233)
   have q477 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q471 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q178 rfl) q476
   have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q7 _ _ _ 2 q252) rfl
   have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q125 rfl
   let q480 := RankCircuits.Cash.Proof.node q266 q37
   have q481 := @RankCircuits.Cash.Proof.mulR ℝ _ q200 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q204) q104 q266 q37 q480 q478 q479 (@RankCircuits.Cash.Proof.aj ℝ q10 q266 q37)
   have q482 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q481 q227 (@RankCircuits.Cash.Proof.ajs ℝ q10 q480 q238)
   have q483 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q7 _ _ _ 2 q250) rfl
   have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q132 rfl
   let q485 := RankCircuits.Cash.Proof.node q66 q270
   have q486 := @RankCircuits.Cash.Proof.mulR ℝ _ q200 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q204) q111 q270 q66 q485 q483 q484 (@RankCircuits.Cash.Proof.ajs ℝ q10 q270 q66)
   have q487 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q238 q480) q485
   have q488 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q482 q486 q487
   have q490 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q491 := @RankCircuits.Cash.Proof.left1 ℝ _ q266 q37 q20 RankCircuits.Cash.Proof.z q266 q490 (@RankCircuits.Cash.Proof.azr ℝ q10 q266)
   let q492 := RankCircuits.Cash.Proof.node q238 q266
   have q493 := @RankCircuits.Cash.Proof.left1 ℝ _ q238 q480 q20 q266 q492 q491 (@RankCircuits.Cash.Proof.aj ℝ q10 q238 q266)
   have q494 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q493 (@RankCircuits.Cash.Proof.aj ℝ q10 q492 q26)
   have q495 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q492 q26) (RankCircuits.Cash.Proof.node q485 q21)
   have q496 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q494 (@RankCircuits.Cash.Proof.aj ℝ q10 q485 q21) q495
   have q498 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q492 q26 q474 q278 _ (@RankCircuits.Cash.Proof.both ℝ _ q225 q219 q238 q266 q278 _ q278
     (@RankCircuits.Cash.Proof.right0 ℝ _ q225 q226 q225 q276 q278 q275 (@RankCircuits.Cash.Proof.aj ℝ q10 q276 q226)) q274 (@RankCircuits.Cash.Proof.azr ℝ q10 q278)) (@RankCircuits.Cash.Proof.aj ℝ _ q278 q26))
     (@RankCircuits.Cash.Proof.right0 ℝ _ q485 q21 q233 q66 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q66 q270 q233 _ q66 q281 (@RankCircuits.Cash.Proof.azr ℝ _ q66)) (@RankCircuits.Cash.Proof.aj ℝ q10 q66 q21))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q500 := Grains.Proof.pre_pos _ 5 _ q53 Grains.Proof.eps_pos
   have q501 := RankCircuits.Cash.Proof.preB q7 _ _ _ 2 5 (@RankCircuits.Cash.Proof.epsR ℝ q10 q223)
   have q502 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q501 rfl
   have q503 := RankCircuits.Cash.Proof.preR q7 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q10 q129)
   have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q503 rfl
   let q505 := RankCircuits.Cash.Proof.pre q7 7 q223
   let q506 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q505
   let q507 := RankCircuits.Cash.Proof.pre q7 5 q129
   let q508 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q507
   have q509 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q502 q504 (@RankCircuits.Cash.Proof.aj ℝ q10 q506 q508)
   have q510 := RankCircuits.Cash.Proof.preR q7 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q10 q23)
   have q511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q510 rfl
   let q512 := RankCircuits.Cash.Proof.node q506 q508
   let q513 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q7 5 q23)
   have q514 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q509 q511 (@RankCircuits.Cash.Proof.ajs ℝ q10 q512 q513)
   have q515 := RankCircuits.Cash.Proof.preR q7 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q10 q61)
   have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q515 rfl
   have q517 := RankCircuits.Cash.Proof.preR q7 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q10 q16)
   have q518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q517 rfl
   let q519 := RankCircuits.Cash.Proof.pre q7 5 q61
   let q520 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q519
   let q521 := RankCircuits.Cash.Proof.pre q7 5 q16
   let q522 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q521
   have q523 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q516 q518 (@RankCircuits.Cash.Proof.ajs ℝ q10 q520 q522)
   let q524 := RankCircuits.Cash.Proof.node q513 q512
   let q525 := RankCircuits.Cash.Proof.node q522 q520
   have q526 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q514 q523 (@RankCircuits.Cash.Proof.aj ℝ q10 q524 q525)
   have q528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q199) (@Eq.refl Bool true)
   have q529 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q204) rfl
   have q530 := @RankCircuits.Cash.Proof.aj ℝ q10 q429 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q204)
   have q531 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q528 q529 q530
   have q532 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 2 q254) rfl
   have q533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q7 _ _ _ 3 q127) rfl
   let q534 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q292
   let q535 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q294
   have q536 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q532 q533 (@RankCircuits.Cash.Proof.ajs ℝ q10 q534 q535)
   have q537 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q429 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q204)) (RankCircuits.Cash.Proof.node q535 q534)
   have q538 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q531 q536 q537
   have q540 := RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q23)
   have q541 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q540 rfl
   have q542 := RankCircuits.Cash.Proof.preR q7 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q204)
   have q543 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) q542 rfl
   let q544 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 4 q23)
   let q545 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre q7 2 q204)
   have q546 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q541 q543 (@RankCircuits.Cash.Proof.ajs ℝ q10 q544 q545)
   have q547 := RankCircuits.Cash.Proof.preB q7 _ _ _ 3 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q129)
   have q548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q547 rfl
   have q549 := RankCircuits.Cash.Proof.preB q7 _ _ _ 5 2 (@RankCircuits.Cash.Proof.epsR ℝ q10 q223)
   have q550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q549 rfl
   let q551 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q507
   let q552 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q505
   have q553 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q548 q550 (@RankCircuits.Cash.Proof.ajs ℝ q10 q551 q552)
   let q554 := RankCircuits.Cash.Proof.node q545 q544
   have q555 := @RankCircuits.Cash.Proof.ajs ℝ q10 q554 (RankCircuits.Cash.Proof.node q552 q551)
   have q556 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q546 q553 q555
   have q558 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q505 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q559 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q507 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   let q560 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q507
   have q561 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q558 q559 (@RankCircuits.Cash.Proof.azl ℝ q10 q560)
   have q562 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q561 (@RankCircuits.Cash.Proof.aj ℝ q10 q560 q554)
   let q563 := RankCircuits.Cash.Proof.node q560 q554
   have q564 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q562 (@RankCircuits.Cash.Proof.aj ℝ q10 q513 q563)
   let q565 := RankCircuits.Cash.Proof.node q513 q563
   have q566 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q564 (@RankCircuits.Cash.Proof.aj ℝ q10 q565 q525)
   have q568 := RankCircuits.Cash.Proof.preB q7 _ _ _ 2 3 (@RankCircuits.Cash.Proof.epsL ℝ q10 q129)
   have q569 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q568 rfl
   have q570 := RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 (@RankCircuits.Cash.Proof.epsL ℝ q10 q23)
   have q571 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q570 rfl
   have q572 := RankCircuits.Cash.Proof.preL q7 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q10 q204)
   have q573 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) q572 rfl
   have q574 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q571 q573 (@RankCircuits.Cash.Proof.ajs ℝ q10 q544 q545)
   have q575 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q574 q569 (@RankCircuits.Cash.Proof.ajs ℝ q10 q554 q560)
   have q576 := RankCircuits.Cash.Proof.preB q7 _ _ _ 2 3 (@RankCircuits.Cash.Proof.epsL ℝ q10 q23)
   have q577 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q576 rfl
   have q578 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q577 q575 (@RankCircuits.Cash.Proof.aj ℝ q10 q513 q563)
   have q579 := RankCircuits.Cash.Proof.preB q7 _ _ _ 2 3 (@RankCircuits.Cash.Proof.epsL ℝ q10 q16)
   have q580 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q579 rfl
   have q581 := RankCircuits.Cash.Proof.preB q7 _ _ _ 2 3 (@RankCircuits.Cash.Proof.epsL ℝ q10 q61)
   have q582 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q581 rfl
   let q583 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q309
   let q584 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307
   have q585 := @RankCircuits.Cash.Proof.mulR ℝ _ q583 q584 q378 q522 q520 q525 q580 q582 (@RankCircuits.Cash.Proof.aj ℝ q10 q522 q520)
   have q586 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q578 q585 (@RankCircuits.Cash.Proof.aj ℝ q10 q565 q525)
   have q588 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q70 q69 q72 q147 _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q70) (RankCircuits.Cash.Proof.normNeg _ _ _ q60 q63)
     (@RankCircuits.Cash.Proof.right1 ℝ _ q65 q39 q72 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q72 q39) (@RankCircuits.Cash.Proof.aj ℝ _ q65 _))) (And.left q78)
   have q589 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q92 (@RankCircuits.Cash.Proof.azr ℝ q10 q39)
   have q590 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q589 (@RankCircuits.Cash.Proof.aj ℝ q10 q65 q39)
   have q591 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q590 (@RankCircuits.Cash.Proof.aj ℝ q10 q95 q147)
   have q592 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q588 q97 q591
   have q593 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 9 3 q80) rfl
   have q594 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q593 q311 (@RankCircuits.Cash.Proof.aj ℝ _ _ q313)
   have q595 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q592 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q287 rfl) q594
   have q597 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q454 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q598 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q454
   let q599 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q300
   have q600 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q597 (@RankCircuits.Cash.Proof.aj ℝ q10 q598 q599)
   have q601 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q204 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q602 := @RankCircuits.Cash.Proof.right1 ℝ _ q359 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q204) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q204) RankCircuits.Cash.Proof.z q359 q601 (@RankCircuits.Cash.Proof.azr ℝ q10 q359)
   have q603 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q602 (@RankCircuits.Cash.Proof.aj ℝ q10 q359 q535)
   let q604 := RankCircuits.Cash.Proof.node q598 q599
   let q605 := RankCircuits.Cash.Proof.node q359 q535
   have q606 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q600 q603 (@RankCircuits.Cash.Proof.aj ℝ q10 q604 q605)
   have q608 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q372 rfl
   have q609 := @RankCircuits.Cash.Proof.mulR ℝ _ q163 q377 q378 q535 q359 q605 q608 q375 (@RankCircuits.Cash.Proof.ajs ℝ q10 q535 q359)
   have q610 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q370 rfl
   have q611 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 10 q80) rfl
   let q612 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q159
   let q613 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q157
   have q614 := @RankCircuits.Cash.Proof.mulR ℝ _ q612 q613 q378 q599 q598 q604 q610 q611 (@RankCircuits.Cash.Proof.ajs ℝ q10 q599 q598)
   have q615 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q614 q609 (@RankCircuits.Cash.Proof.aj ℝ q10 q604 q605)
   have q617 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q114) q246 (@RankCircuits.Cash.Proof.azr ℝ q10 q116)
   have q618 := And.left (@RankCircuits.Cash.Rules.abs_rule ℝ q10 q113)
   have q619 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q617 q618
   have q621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q288 rfl
   have q622 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q292) q295
   have q623 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q621 q291 q622
   have q626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q374 rfl
   have q627 := @RankCircuits.Cash.Proof.mulR ℝ _ q376 q351 q378 q295 q429 (RankCircuits.Cash.Proof.node q429 q295) q373 q626 (@RankCircuits.Cash.Proof.ajs ℝ q10 q295 q429)
   have q629 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q23 (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   let q630 := RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q23
   have q631 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q391 q629 (@RankCircuits.Cash.Proof.azl ℝ q10 q630)
   have q632 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q612 q613) q630
   have q633 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q631 q632
   have q635 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q159) rfl
   have q636 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q157) rfl
   let q637 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q159
   let q638 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q157
   have q639 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q635 q636 (@RankCircuits.Cash.Proof.aj ℝ q10 q637 q638)
   have q640 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q426 rfl
   have q641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 10 1 q80) rfl
   let q642 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q199
   let q643 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q430
   have q644 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q640 q641 (@RankCircuits.Cash.Proof.aj ℝ q10 q642 q643)
   have q645 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q637 q638) (RankCircuits.Cash.Proof.node q642 q643)
   have q646 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q639 q644 q645
   have q647 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q23) rfl
   have q648 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨2, 0, 0⟩) (⟨12, 0, 0⟩) q155 rfl
   let q649 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q23
   have q650 := @RankCircuits.Cash.Proof.ajs ℝ q10 q649 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q159)
   have q651 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q647 q648 q650
   have q652 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q159 (⟨0, 4, 0⟩) (⟨12, 0, 0⟩) (⟨8, 0, 0⟩) rfl
   let q653 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q159
   have q654 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q652 (@RankCircuits.Cash.Proof.aj ℝ q10 q653 q638)
   let q655 := RankCircuits.Cash.Proof.node q643 q649
   have q656 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q643 q649) (@RankCircuits.Cash.Proof.aj ℝ q10 q642 q655)
   have q657 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q653 q638) (RankCircuits.Cash.Proof.node q642 q655)
   have q658 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q654 q656 q657
   have q659 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q646 q651 q658
   have q660 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q460 (Grains.Proof.pos (⟨2, 0, 0⟩) _ q151 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q662 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q199 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q663 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q430 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q664 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q23 (⟨0, 24, 0⟩) (⟨24, 0, 0⟩) rfl
   have q665 := @RankCircuits.Cash.Proof.both ℝ _ q431 q437 q643 q649 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q663 q664 q35
   have q666 := @RankCircuits.Cash.Proof.both ℝ _ q429 q443 q642 q655 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q662 q665 q35
   have q667 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q159 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q668 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q157 (⟨0, 24, 0⟩) (⟨0, 8, 0⟩) (⟨0, 32, 0⟩) rfl
   let q669 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q157
   have q670 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q667 q668 (@RankCircuits.Cash.Proof.azl ℝ q10 q669)
   have q671 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q670 q666 (@RankCircuits.Cash.Proof.azr ℝ q10 q669)
   have q673 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q157) rfl
   have q675 := Grains.Proof.pos (⟨32, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q676 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q680 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
   have q681 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q125 rfl
   let q682 := RankCircuits.Cash.Proof.node q130 q37
   have q683 := @RankCircuits.Cash.Proof.mulL ℝ _ q105 q116 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q204) q37 q130 q682 q681 q128 (@RankCircuits.Cash.Proof.ajs ℝ q10 q37 q130)
   have q684 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q683 q680 (@RankCircuits.Cash.Proof.aj ℝ q10 q682 q66)
   have q685 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q185 q124 q684
   have q686 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q16) rfl
   have q687 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q19) rfl
   have q688 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q687 q139 (@RankCircuits.Cash.Proof.aj ℝ q10 q20 q140)
   have q689 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q20 q140) q21
   have q690 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q688 q686 q689
   have q695 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q492 q140 q474 q278 _ (@RankCircuits.Cash.Proof.both ℝ _ q225 q219 q238 q266 q278 _ q278
     (@RankCircuits.Cash.Proof.right0 ℝ _ q225 q226 q225 q276 q278 q275 (@RankCircuits.Cash.Proof.aj ℝ q10 q276 q226)) q274 (@RankCircuits.Cash.Proof.azr ℝ q10 q278)) (@RankCircuits.Cash.Proof.aj ℝ q10 q278 q140))
     (@RankCircuits.Cash.Proof.right0 ℝ _ q485 q21 q233 q66 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q66 q270 q233 _ q66 q281 (@RankCircuits.Cash.Proof.azr ℝ _ q66)) (@RankCircuits.Cash.Proof.aj ℝ q10 q66 q21))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q699 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q381 rfl
   have q700 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q383 rfl
   let q701 := RankCircuits.Cash.Proof.node q583 q584
   have q702 := @RankCircuits.Cash.Proof.mulR ℝ _ q174 q172 q378 q583 q584 q701 q699 q700 (@RankCircuits.Cash.Proof.aj ℝ q10 q583 q584)
   have q703 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q380 q702 (@RankCircuits.Cash.Proof.aj ℝ q10 q367 q701)
   have q705 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q167 rfl
   have q706 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q169 rfl
   let q707 := RankCircuits.Cash.Proof.node q385 q386
   have q708 := @RankCircuits.Cash.Proof.mulL ℝ _ q65 q39 q408 q386 q385 q707 q705 q706 (@RankCircuits.Cash.Proof.ajs ℝ q10 q386 q385)
   have q709 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q708 (@RankCircuits.Cash.Proof.aj ℝ q10 q158 q707)
   have q710 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q592 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q151 rfl) q709
   have q714 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q102 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q287 rfl) (@RankCircuits.Cash.Proof.mulL ℝ _ q95 _ _ _ q701 _ q593
     (@RankCircuits.Cash.Proof.mulL ℝ _ q66 q21 _ q584 q583 q701 (@RankCircuits.Cash.Proof.mLeaf ℝ _ q61 _ q307 _ _ _ q303 (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ q16 _ q309 _ _ _ q305 (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.ajs ℝ _ q584 q583)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q701))
   have q718 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q515 rfl
   have q719 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q517 rfl
   let q720 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q519
   let q721 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q521
   have q722 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q718 q719 (@RankCircuits.Cash.Proof.ajs ℝ q10 q720 q721)
   let q723 := RankCircuits.Cash.Proof.node q721 q720
   have q724 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q514 q722 (@RankCircuits.Cash.Proof.aj ℝ q10 q524 q723)
   have q738 := fun (q1 : ¬q6 ≤ q2 / q8) => have q194 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q193 (@RankCircuits.Cash.Proof.negLE ℝ _ q6 _ q1) :); have q203 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q194
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q178 rfl) q202 :); have q214 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q203 (RankCircuits.Cash.Proof.heqMul _ _ _ q213 q209)
     (@RankCircuits.Cash.Proof.both ℝ _ q200 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q200 _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
     have q236 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q185 q214 q235 :); have q489 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q123 q214 q488 :);
     have q539 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q346 q214 q538 :); have q557 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q539
     (Grains.Proof.pos (⟨2, 0, 0⟩) _ q178 rfl) q556 :); have q620 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q619 q214 q227 :);
     have q624 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q620 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q287 rfl) q623 :);
     have q625 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q624 (@RankCircuits.Cash.Proof.hmul ℝ _ _ _ _ q378 _ q354 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q178 rfl)
     (@RankCircuits.Cash.Proof.mulL ℝ _ _ q351 q378 q534 q429 _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ q292 _ _ _ q356 (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ q23 _ q199 _ _ _ q195 (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.ajs ℝ _ q534 q429))) (@RankCircuits.Cash.Proof.right1 ℝ _ q429 q534 _ q295 _ (@RankCircuits.Cash.Proof.left1 ℝ _ q295 _ q534 _ q295 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q292 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ q10 q295)) (@RankCircuits.Cash.Proof.aj ℝ _ q429 q295)) :); have q628 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q178 rfl) q625 q627 :);
     have q678 := (fun (q45 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q27 q21)) => have q149 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q136
     (RankCircuits.Cash.Proof.heqMul _ _ _ q45 q143) q148 :); have q150 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q102 q149
     (@RankCircuits.Cash.Proof.both ℝ _ q95 _ q145 q147 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q130 q140 q95 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q95 q140) (@RankCircuits.Cash.Proof.aj ℝ _ q130 _)) q63
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q166 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q150 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q151 rfl) q165 :);
     have q245 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q236 (RankCircuits.Cash.Proof.heqMul _ _ _ q45 q143) q244 :);
     have q286 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q245 q273 q285 :); have q315 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q286
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q287 rfl) q314 :); have q369 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q315 q361 q368 :);
     have q389 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q178 rfl) q369 q388 :); have q390 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q177 q389
     (@RankCircuits.Cash.Proof.both ℝ _ q158 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q160 _ q158 _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q158 q160) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.both ℝ _ q174 q172 q385 q386 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q173 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q171 _ _ (@Eq.refl Bool true)) q35)
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q400 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q166 q390 q399 :);
     have q448 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q400 q420 q447 :); have q497 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q489 q45 q496 :);
     have q499 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q477 q497 q498 :); have q527 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q499
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q500 rfl) q526 :); have q567 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q527 q557 q566 :);
     have q587 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q178 rfl) q567 q586 :); have q596 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q587 q595
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q313 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.both ℝ _ q583 q584 q310 q308 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q309 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q307 _ _ (@Eq.refl Bool true)) q35)
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q607 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q464 q596 q606 :);
     have q616 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q178 rfl) q607 q615 :); have q634 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q616 q628 q633 :);
     have q661 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q634 q660 q659 :);
     have q672 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q448 q661 q671 :); have q674 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q54 rfl) q672 q673 :); have q677 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q674 q675 q676 :); (RankCircuits.Cash.Proof.hfalse q677 :) :); have q736 := (fun
     (q679 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q38 q39)) => have q691 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q685
     (RankCircuits.Cash.Proof.heqMul _ _ _ q679 q690) (@RankCircuits.Cash.Proof.both ℝ _ q682 q66 _ q21 q145 _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q20 q140 q682 q130 q145 (@RankCircuits.Cash.Proof.left1 ℝ _ q130 q37 q20 _ q130 q490
     (@RankCircuits.Cash.Proof.azr ℝ q10 q130)) (@RankCircuits.Cash.Proof.aj ℝ q10 q130 q140)) (@RankCircuits.Cash.Proof.aj ℝ q10 q66 q21) (@RankCircuits.Cash.Proof.aj ℝ _ q145 _)) :);
     have q692 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q691 q592 (@RankCircuits.Cash.Proof.both ℝ _ q145 _ q95 q147 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q130 q140 q95 _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q140 q95) (@RankCircuits.Cash.Proof.aj ℝ _ q130 _)) q63 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q693 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q692
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q151 rfl) q165 :); have q694 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q489 (RankCircuits.Cash.Proof.heqMul _ _ _ q679 q690)
     (@RankCircuits.Cash.Proof.both ℝ _ _ q485 _ q21 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q20 q140 _ q492 _ q493 (@RankCircuits.Cash.Proof.aj ℝ _ q492 q140)) (@RankCircuits.Cash.Proof.aj ℝ q10 q485 q21)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q696 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q477 q694 q695 :);
     have q697 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q696 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q287 rfl) (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ _ q312 _ _ q302
     (@RankCircuits.Cash.Proof.mulL ℝ _ q66 q21 _ q584 q583 _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ q61 _ q307 _ _ _ q303 (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ q16 _ q309 _ _ _ q305 (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.ajs ℝ _ q584 q583)) (@RankCircuits.Cash.Proof.aj ℝ _ q312 _)) :); have q698 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q697 q361
     (@RankCircuits.Cash.Proof.left0 ℝ _ q312 _ _ q367 _ q366 (@RankCircuits.Cash.Proof.aj ℝ _ q367 _)) :); have q704 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q178 rfl) q698 q703 :);
     have q711 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q704 q710 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q158 q707 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q160 _ q158 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q160 q158) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.both ℝ _ q174 q172 q385 q386 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q173 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q171 _ _ (@Eq.refl Bool true)) q35) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
     have q712 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q693 q711 q399 :);
     have q713 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q712 q420 q447 :); have q715 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q679 q690)
     (@RankCircuits.Cash.Proof.mulL ℝ _ _ q21 _ q38 q39 _ (@RankCircuits.Cash.Proof.mulL ℝ _ q20 q140 _ q37 q26 q38 q138 (@RankCircuits.Cash.Proof.mLeaf ℝ _ q23 _ q23 _ _ _ (@RankCircuits.Cash.Proof.epsR ℝ q10 q23) (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.aj ℝ q10 q37 q26)) q137 (@RankCircuits.Cash.Proof.aj ℝ q10 q38 q39)) :); have q716 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q236 q715
     (@RankCircuits.Cash.Proof.both ℝ _ _ q242 q38 q39 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q37 q26 _ q240 _ q239 (@RankCircuits.Cash.Proof.aj ℝ _ q240 q26)) (@RankCircuits.Cash.Proof.aj ℝ q10 q242 q39)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q717 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q716 q273 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q270 _ q147 _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q240 q26 _ q278 _ q279 (@RankCircuits.Cash.Proof.aj ℝ _ q278 q26)) q283 (@RankCircuits.Cash.Proof.aj ℝ _ _ q147)) :);
     have q725 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q717 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q500 rfl) q724 :);
     have q726 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q725 q557 (@RankCircuits.Cash.Proof.left0 ℝ _ q524 q723 _ q565 _ q564 (@RankCircuits.Cash.Proof.aj ℝ _ q565 q723)) :);
     have q727 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q178 rfl) q726 (@RankCircuits.Cash.Proof.mulR ℝ _ _ q313 q378 q565 q723 _ q578
     (@RankCircuits.Cash.Proof.mulR ℝ _ q310 q308 q378 q721 q720 q723 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ q309 q521 _ _ _ q579 (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ q307 q519 _ _ _ q581 (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.aj ℝ _ q721 q720)) (@RankCircuits.Cash.Proof.aj ℝ _ q565 q723)) :); have q728 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q714 q727
     (@RankCircuits.Cash.Proof.both ℝ _ _ q701 _ q313 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q599 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q599) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.both ℝ _ q583 q584 q310 q308 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q309 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q307 _ _ (@Eq.refl Bool true)) q35)
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q729 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q464 q728 q606 :);
     have q730 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q178 rfl) q729 q615 :); have q731 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q730 q628 q633 :);
     have q732 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q731 q660 q659 :);
     have q733 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q713 q732 q671 :); have q734 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q54 rfl) q733 q673 :); have q735 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q734 q675 q676 :); (RankCircuits.Cash.Proof.hfalse q735 :) :); (Or.elim (Or.imp q31 q43 (And.right (And.right q44))) q678 q736 :)
   exact Classical.byContradiction q738)

end Window
end OAI.NumberTheory.EllipticRank.Inv.Palette
