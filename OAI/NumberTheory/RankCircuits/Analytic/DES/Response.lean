-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Power
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Line

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta Tally
open scoped Topology

/-- Low order plus high amplitudes distributed over a stroke. -/
def train (m : ℕ) (s : Stroke) (p : ℝ → ℝ) (i : ℝ) :=
  if i = 0 then (m:ℝ) else p i * s.wt i

def strike (s : Stroke) (p : ℝ → ℝ) (u : ℝ) : ℂ :=
  ∑ i ∈ s.times, p i * s.wt i * tone (-u) i

lemma strike_offset (s : Stroke) (p : ℝ → ℝ) (b u : ℝ) :
    strike s (fun i => p i + b) u = strike s p u + b * s.probe (-u) := by
  unfold strike Stroke.probe
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_add,add_mul,add_mul,mul_assoc (b:ℂ)]

lemma strike_bound (s : Stroke) {p : ℝ → ℝ} {B : ℝ} (bound : ∀ i, |p i| ≤ B) (u) :
    ‖strike s p u‖ ≤ B := by
  apply (norm_sum_le ..).trans
  nth_rw 1 [← mul_one B, ← s.total]
  (suffices q0 : ∀ (i : ℝ), (i ∈ s.times) → @LE.le ℝ instPreorder.toLE (@Norm.norm ℂ NonUnitalSeminormedRing.toSeminormedAddCommGroup.toNorm (Complex.ofReal (p i) * Complex.ofReal (s.wt i) * tone (-u) i)) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ
     (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) B (s.wt i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Sums.self ℝ instField ℝ (Finset.sum s.times) (sumSummator s.times) (fun i => s.wt i) True.intro
      exact @Sums.along _ _ _ _ _ LE.le false (sumLe s.times) _ _ _ _ (@Sums.self ℝ _ ℝ _ _ _ True.intro) (Sums.mul_left _ B q1) True.intro q0))
  intro i hi
  rw [norm_mul,norm_mul,norm_tone,mul_one,Complex.norm_real,Complex.norm_real]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := s.wt i
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
   let q6 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
   have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left
     (@Cash.Rules.abs_rule ℝ q4 q2))
   have q8 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.preR (|p i|) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
   let q12 := Cash.Proof.pre |p i| 1 q5
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q12) (@Eq.refl Bool true)
   let q14 := Cash.Proof.pre |p i| 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|p i|)) q15
   have q17 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 B) q16 q17
   have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (bound i)
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q21 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|p i|)) q20 q21
   have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (And.left (@Cash.Rules.abs_rule ℝ q4 (p i)))
   have q24 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps))
   have q26 := Cash.Proof.hadd _ _ _ _ _ q19 q23 (Cash.Proof.left0 _ _ _ _ _ q24 q25)
   let q27 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q28 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q27)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (Stroke.nn _ _ hi)
   have q31 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q26 q30 q29
   have q32 := Eq.trans (Cash.Rules.realNorm (p i)) (@Cash.Proof.normAtom ℝ q4 (|p i|))
   have q33 := Cash.Proof.preL (|p i|) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   have q35 := Eq.trans (Cash.Rules.realNorm q2) (@Cash.Proof.normAtom ℝ q4 (|q2|))
   have q36 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre B 1 q27) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ B q2 _ _ _ (@Cash.Proof.normAtom ℝ q4 B) (@Cash.Proof.normAtom ℝ _ q2) q29) q36
   have q38 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 1 q27))
   have q39 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q32 q35 q34) q37 q38
   have q42 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q48 := fun (q46 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ q6 _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ q6 (@Cash.Proof.normAtom ℝ q4 (|q2|)) q8)
     (@Cash.Proof.aj ℝ _ _ q6)) q46
   have q50 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q50
   have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) q8
   have q53 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) q6
   have q55 := fun (q49 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q51 q52 q53) q49
   have q56 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
   have q61 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q27)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
   have q63 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q63 rfl
   have q65 := Cash.Proof.mulL _ _ _ _ _ _ q62 q64 (@Cash.Proof.ajs ℝ _ _ _)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 rfl
   have q67 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
   have q69 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 q5))
   have q70 := Cash.Proof.hmul _ _ _ _ _ q19 q7 (Cash.Proof.mulL _ _ _ _ _ _ q66 q68 q69)
   have q75 := fun (q1 : ¬‖p i‖ * ‖q2‖ ≤ B * q2) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (Cash.Proof.negLE _ _ _ q1) :); have q41 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q31 q40
     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q36 (@Cash.Proof.azl ℝ _ _)) :); have q44 := (fun (q3 : Cash.Proof.Holds Cash.Proof.Kind.ge q6) => have q11 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q7 q3 q8) q10 :);
     have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q11 q13) q41 q42 :); (Cash.Proof.hfalse q43 :) :); have q71 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q70 q40 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q42 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q73 := (fun (q45 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) => have q59 := (fun
     (q57 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) q6)) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q57 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q30 q45 (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.both ℝ _ _ q6 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))) :); have q60 := (Or.resolve_right (Or.imp q48 q55
     (And.right q56)) q59 :); have q72 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q60 q65) q71 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q36
     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q72 :) :); (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q44 q73 :)
   exact Classical.byContradiction q75)

/-- Residual waveform after modulation with coefficients z. -/
def residual (A : Band) (m : ℕ) (z : ℝ → ℂ) (u : ℝ) :=
  m * flash A (center u) + z u * flash refBand (center u)


variable {A : Band} {m : ℕ} {p : ℝ → ℝ} {s : Stroke} {D L B : ℝ}

lemma shelf_center (sh : Shelf D A) (u : ℝ) : ‖flash A (center u)‖ ≤ 2*D :=
  sh.norm_flash (by change (0:ℝ)<1/2; (set_option backward.isDefEq.respectTransparency false in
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
                                       exact Classical.byContradiction q16)) (by change (1:ℝ)/2<1; (set_option backward.isDefEq.respectTransparency false in
                                                                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                    have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                    have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                                                                                    have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                    have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                                                                                                    have q8 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                    have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q8
                                                                                                    have q10 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                                                                    have q11 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q7) q9 q10
                                                                                                    have q13 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q6
                                                                                                    have q14 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                                    have q16 := fun (q1 : @Not (@LT.lt ℝ _ (1 / 2) 1)) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11
                                                                                                      (Cash.Proof.negLT _ _ _ q1) :); have q15 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q13 q14 :); (Cash.Proof.hfalse q15 :)
                                                                                                    exact Classical.byContradiction q16))

lemma residual_bound (sh : Shelf D A) {z : ℝ → ℂ} {u : ℝ} (hz : ‖z u‖ ≤ B) (m : ℕ) :
    ‖residual A m z u‖ ≤ m * (2*D) + B * (2*D) := by
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul, Complex.norm_natCast]
  have := (norm_nonneg _).trans hz
  gcongr
  · exact shelf_center sh u
  · exact shelf_center (shelf_ref sh.large) u

lemma train_chord (A : Band) (m : ℕ) (p : ℝ → ℝ) (g : Gaps L s.times) (u : ℝ) :
    chord A s.times (train m s p) u = residual A m (strike s p) u := by
  rw [chord,Finset.sum_insert g.no,train,if_pos rfl,sound_zero,residual,
    Complex.ofReal_natCast,strike,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have ne := (g.pos i hi).ne'
  rw [train,if_neg ne,Complex.ofReal_mul,sound,exactBand,if_neg ne]
  ac_rfl

lemma train_amount (ready : s.Ready L B) (hp : ∀ i, p i ∈ Set.Icc 1 B) (low : 0 < m) :
    Amount (m + B) s.times m (train m s p) := by
  have hi (i) (h : i ∈ s.times) :
      s.wt i ≤ train m s p i ∧ train m s p i ≤ B * s.wt i := by
    rw [train,if_neg (ready.1.pos i h).ne']
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                        have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (p i) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                        have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) q4 q5
                        have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (And.left (hp i))
                        have q8 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (s.wt i) 1 Cash.Proof.eps)
                        have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (p i) _ _ _ 1 q8) rfl
                        have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) (@Cash.Proof.normAtom ℝ q2 (s.wt i)) q9
                        have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (p i) 1 (Cash.Proof.pre (s.wt i) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.wt i)) (Cash.Proof.normNeg _ _ _ q10 q11) (@Cash.Proof.aj ℝ _ _ _)
                        have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.wt i)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                          (@Cash.Proof.azr ℝ _ _)) (Stroke.nn _ _ h)
                        have q15 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ _ _ rfl) q7 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q3 (@Cash.Proof.azl ℝ _ _))) q14 q9
                        have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q8 rfl
                        have q18 := Cash.Proof.mulL _ _ _ _ _ _ q17 q9 (@Cash.Proof.aj ℝ _ _ _)
                        have q21 := fun (q1 : ¬s.wt i ≤ p i * s.wt i) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q16 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q13 q15
                          (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q19 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q7 q16 q18 :);
                          have q20 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q19 q13 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q11 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q20 :)
                        exact Classical.byContradiction q21)
                     | (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (p i) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) q3
                        have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (p i) 1 Cash.Proof.eps))
                        have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 B) q4 q5
                        have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (And.right (hp i))
                        have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                          (@Cash.Proof.azr ℝ _ _)) (Stroke.nn _ _ h)
                        have q9 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (p i) 1 Cash.Proof.eps)
                        have q10 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (s.wt i) _ _ _ 1 q9) rfl
                        have q11 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (s.wt i) 1 Cash.Proof.eps)
                        have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q11) rfl
                        have q13 := Cash.Proof.mulL _ _ _ _ _ _ q10 q12 (@Cash.Proof.aj ℝ _ _ _)
                        have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (s.wt i) _ _ _ 1 q9) rfl
                        have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) (@Cash.Proof.normAtom ℝ q2 (s.wt i)) q14
                        have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre B 1 (Cash.Proof.pre (s.wt i) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ B _ _ _ _ (@Cash.Proof.normAtom ℝ q2 B) (@Cash.Proof.normAtom ℝ q2 (s.wt i)) q12) q16
                        have q18 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (s.wt i) 1 (Cash.Proof.pre (p i) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 1 (Cash.Proof.pre
                          (s.wt i) 1 Cash.Proof.eps)))
                        have q21 := fun (q1 : ¬p i * s.wt i ≤ B * s.wt i) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q17 q18) (Cash.Proof.negLE _ _ _ q1) :);
                          have q20 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q7 q8 q13) q19 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q16 (@Cash.Proof.azl ℝ _ _)) :);
                          (Cash.Proof.hfalse q20 :)
                        exact Classical.byContradiction q21))
  refine ⟨low,if_pos rfl,fun i h =>
    ⟨(ready.2 i h).1.trans (hi i h).1,(hi i h).2.trans (ready.2 i h).2⟩, ?_⟩
  rw [Finset.sum_insert ready.1.no, train, if_pos rfl]
  apply add_le_add le_rfl
  nth_rw 1 [← mul_one B,← s.total]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i h => (hi i h).2

lemma train_fee (m : ℕ) (g : Gaps L s.times) (bound : ∀ i, |p i| ≤ B) :
    energyFee s.times (train m s p) ≤ B^2 * energyFee s.times s.wt := by
  unfold energyFee
  (suffices q0 : ∀ (i : ℝ), (i ∈ s.times) → @LE.le ℝ _ (train m s p i ^ 2 * i) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (B ^ 2) (s.wt i ^ 2 * i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      exact @Sums.along _ _ _ _ _ LE.le false (sumLe s.times) _ _ _ _ (@Sums.self ℝ _ ℝ _ _ _ True.intro) (@Sums.mul_left ℝ _ ℝ _ _ _ _ _ (@Sums.self ℝ _ ℝ _ _ _ True.intro)) True.intro q0))
  intro i hi
  rw [train,if_neg (g.pos i hi).ne',mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                        let q3 := Cash.Proof.pre |p i| 1 Cash.Proof.eps
                                        have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|p i|)) q4
                                        have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                        have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 B) q5 q6
                                        have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 (bound i)
                                        have q9 := And.left (And.right (@Cash.Rules.abs_rule ℝ q2 (p i)))
                                        let q10 := Cash.Proof.pre (p i) 1 Cash.Proof.eps
                                        have q11 := @Cash.Proof.cLeaf ℝ q2 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) q11
                                        have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                        have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|p i|)) q12 q13
                                        have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q9
                                        have q16 := Cash.Proof.hadd _ _ _ _ _ q8 q15 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q3 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                        have q17 := Cash.Proof.preL (p i) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
                                        have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                        have q19 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q10)
                                        have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q19 rfl
                                        have q21 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.aj ℝ _ _ _)
                                        have q22 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
                                        have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q22 rfl
                                        have q24 := Cash.Proof.preB B _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                        have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                        have q26 := Cash.Proof.mulR _ _ _ _ _ _ q23 q25 (@Cash.Proof.ajs ℝ _ _ _)
                                        have q27 := Cash.Proof.mulL _ _ _ _ _ _ q21 q26 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                        have q28 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q16 q8 q27
                                        have q29 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 (p i))
                                        have q30 := Cash.Proof.preB (p i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                        have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                        have q32 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 B)
                                        have q33 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre B 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q34 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q32 q25) q33
                                        have q35 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (p i) 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 2 Cash.Proof.eps))
                                        have q36 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q29 q31) q34 q35
                                        have q38 := And.right (And.right (@Cash.Rules.abs_rule ℝ q2 (p i)))
                                        have q39 := @Cash.Proof.cLeaf ℝ q2 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q40 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                        have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|p i|)) (Cash.Proof.normNeg _ _ _ q12 q39) q40
                                        have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 (And.left q38)
                                        have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                        have q44 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q10)
                                        have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                        have q46 := Cash.Proof.mulR _ _ _ _ _ _ q43 q45 (@Cash.Proof.ajs ℝ _ _ _)
                                        have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                        have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
                                        have q49 := Cash.Proof.mulR _ _ _ _ _ _ q47 q48 (@Cash.Proof.ajs ℝ _ _ _)
                                        have q50 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (p i) 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (p i) 1 q3))) (Cash.Proof.node
                                          (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 q10)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 q3)))
                                        have q51 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q16 q42 (Cash.Proof.mulL _ _ _ _ _ _ q49 q46 q50)
                                        have q54 := fun (q1 : ¬p i ^ 2 ≤ B ^ 2) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (Cash.Proof.negLE _ _ _ q1) :); have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q37 q51
                                          (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                          have q53 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q28 q52 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q33
                                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
                                          (Cash.Proof.hfalse q53 :)
                                        exact Classical.byContradiction q54)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                   have q3 := Cash.Proof.preB (s.wt i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                                                                   have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q3 rfl
                                                                                   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                   have q6 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                                                                   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q5 q6
                                                                                   have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Gaps.pos g _ hi)
                                                                                   have q9 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre i 1 Cash.Proof.eps)
                                                                                   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (s.wt i) _ _ _ 2 q9) rfl
                                                                                   have q11 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ q4) q8 q10
                                                                                   have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.powDouble ℝ _ _ 1 _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAtom ℝ _ _)) q4)
                                                                                     (@Cash.Proof.normAtom ℝ q2 i) q10
                                                                                   have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (s.wt i) 2 (Cash.Proof.pre i 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q12 q13) (@Cash.Proof.azl ℝ _ _)
                                                                                   have q17 := fun (q1 : ¬0 ≤ s.wt i ^ 2 * i) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                     have q16 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q11 q15 q13 :); (Cash.Proof.hfalse q16 :)
                                                                                   exact Classical.byContradiction q17))

variable {K : Type} [Field K] [NumberField K] {z : ℝ → ℂ}

lemma Wash.power_limit [IsGalois ℚ K] (w : Wash L B) (rh : RH K)
    (sh : Shelf D A) (m : ℕ) {R : ℝ} (bound : ∀ i, |p i| ≤ R)
    (lim : ∀ v : Spectrum K,
      Tendsto (fun n => strike (w.stroke n) p v.z.im) atTop (𝓝 (z v.z.im))) :
    Tendsto (fun n => power K A (w.stroke n).times (train m (w.stroke n) p)) atTop
      (𝓝 (energy K (residual A m z))) := by
  have t : Tendsto (fun n => energy K (residual A m (strike (w.stroke n) p))) atTop
      (𝓝 (energy K (residual A m z))) :=
    energy_limit K (Eventually.of_forall fun n u =>
      residual_bound sh (strike_bound _ bound u) m)
      (fun v => ((lim v).mul_const _).const_add _)
  apply t.congr'
  filter_upwards [w.ready] with n h
  rw [power_eq rh, funext (train_chord A m p h.1)]

def tint (p q : ℝ → ℝ) (i : ℝ) := if i = 0 then 1 else p i / q i

lemma tint_train (s : Stroke) (m : ℕ) (p : ℝ → ℝ) {q} (hq : ∀ i, 0 < q i) :
    tint p q * train m s q = train m s p := by
  funext i
  rw [Pi.mul_apply,tint,train,train]
  split
  · rw [one_mul]
  · rw [← mul_assoc,div_mul_cancel₀ _ (hq i).ne']

lemma background (K : Type) [Field K] [NumberField K] {R : ℝ}
    (bound : ∀ i, |p i| ≤ R) :
    ∃ B b : ℝ, 0 < B ∧ (∀ i, p i + b ∈ Set.Icc 1 B) ∧
      ∀ i, Hue K (tint p (fun j => p j + b) i) := by
  have r : 0 ≤ R := by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have q3 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                          (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q2 (p 0)))
                        have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |p 0| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|p 0|)) q4
                        have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |p 0| 1 Cash.Proof.eps))
                        have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q5 q6
                        have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (bound 0)
                        have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q9
                        have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                        have q16 := fun (q1 : ¬0 ≤ R) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.Proof.hadd _ _ _ _ _ q8 q13 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q9
                          (@Cash.Proof.azr ℝ _ _)) :); have q15 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q3 q14 q4 :); (Cash.Proof.hfalse q15 :)
                        exact Classical.byContradiction q16)
  have d1 := one_d K
  let b := 1 + (d K + 1)*R
  have amp (i) : p i + b ∈ Set.Icc 1 (b + R) :=
    ⟨by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 qi2
         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
         have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
         let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps)
         have q6 := @Cash.Proof.ajs ℝ q2 q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
         have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q4 q6
         have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 d1
         have q9 := Cash.Proof.right0 _ _ _ _ _ q3 (@Cash.Proof.azl ℝ q2 q5)
         have q10 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q8 q9
         have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
         have q12 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q11
         have q13 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q14 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q5
         have q15 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q12 q8 (Cash.Proof.right0 _ _ _ _ _ q13 q14)
         have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
         let q17 := Cash.Proof.pre R 1 Cash.Proof.eps
         have q18 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
         have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q16 q18
         have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 r
         have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q17) rfl
         have q22 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q17)
         have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
         have q24 := Cash.Proof.mulL _ _ _ _ _ _ q21 q23 (@Cash.Proof.aj ℝ _ _ _)
         have q25 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q15 q20 q24
         have q26 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normMul ℝ _ _ R _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q5 _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ q5 _))
           (@Cash.Proof.normAtom ℝ q2 R) q24) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         have q27 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) q26 (@Cash.Proof.ajs ℝ _ _ _)
         let q28 := Cash.Proof.pre (p i) 1 Cash.Proof.eps
         have q29 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q30 := @Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q31 := Cash.Proof.both _ _ _ _ _ _ _ q3 q30 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
         have q32 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (d K) 1 q17) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
         have q34 := Cash.Proof.both _ _ _ _ _ _ _ q33 q29 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
         let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
         have q36 := Cash.Proof.right0 _ _ _ _ _ q3 (@Cash.Proof.azl ℝ q2 q35)
         let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d K) 1 q17)
         have q38 := Cash.Proof.right0 _ _ _ _ _ q36 (@Cash.Proof.aj ℝ q2 q35 q37)
         have q39 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q35 q37) (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
         have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q27 q34) (Cash.Proof.right0 _ _ _ _ _ q38 q39)
         have q43 := And.right (And.right (@Cash.Rules.abs_rule ℝ q2 (p i)))
         have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) q29
         have q45 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q46 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |p i| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q28)
         have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|p i|)) (Cash.Proof.normNeg _ _ _ q44 q45) q46
         have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 (And.left q43)
         have q49 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |p i| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|p i|)) q49
         have q51 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |p i| 1 Cash.Proof.eps))
         have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q50 q51
         have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (bound i)
         have q54 := Cash.Proof.hadd _ _ _ _ _ q48 q53 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q49 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have q59 := fun (q1 : ¬1 ≤ p i + b) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 (Cash.Proof.negLE _ _ _ q1) :); have q42 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q25 q41 (@Cash.Proof.right0 ℝ _ _ _ _ _ _
           (@Cash.Proof.both ℝ _ _ _ q35 q37 _ _ _ q30 q32 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)) :); have q55 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q42 q54
           (Cash.Proof.right1 _ _ _ _ _ q45 q18) :); have q56 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q10 q55 q23 :); have q57 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q41 q54
           (@Cash.Proof.both ℝ _ _ _ _ _ q37 _ q37 (@Cash.Proof.left0 ℝ _ q35 q37 _ _ q37 (@Cash.Proof.cLeaf ℝ _ q17 _ _ rfl) (@Cash.Proof.azl ℝ _ q37)) q45 (@Cash.Proof.azr ℝ _ q37)) :);
           have q58 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q56 q57 q32 :); (Cash.Proof.hfalse q58 :)
         exact Classical.byContradiction q59), by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2
                                                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   have q3 := And.left (And.right (@Cash.Rules.abs_rule ℝ q2 (p i)))
                                                   let q4 := Cash.Proof.pre (p i) 1 Cash.Proof.eps
                                                   have q5 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) q5
                                                   have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |p i| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|p i|)) q6 q7
                                                   have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 q3
                                                   let q10 := Cash.Proof.pre R 1 Cash.Proof.eps
                                                   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q10) rfl
                                                   have q12 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q10)
                                                   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                                   have q14 := Cash.Proof.mulL _ _ _ _ _ _ q11 q13 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _))
                                                     (@Cash.Proof.normAtom ℝ q2 R) q14
                                                   have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q15 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) q16 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q18 := @Cash.Proof.aLeaf ℝ q2 q10 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q19 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q10)
                                                   have q20 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q10)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 q10))
                                                   have q21 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q18 q19) q20
                                                   have q22 := Cash.Proof.normAdd _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q2 R) q21
                                                   have q23 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q24 := @Cash.Proof.cLeaf ℝ q2 q10 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                   have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                   have q26 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (d K) 1 q10) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                   let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                   have q29 := Cash.Proof.left0 _ _ _ _ _ q23 (@Cash.Proof.azl ℝ q2 q28)
                                                   have q30 := @Cash.Proof.aLeaf ℝ q2 q10 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q31 := @Cash.Proof.aj ℝ q2 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                                   have q32 := @Cash.Proof.azr ℝ q2 (Cash.Proof.node q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10))
                                                   have q33 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q29 q30 q31) q26 q32
                                                   have q34 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q22 q27) q33
                                                   have q36 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |p i| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|p i|)) q36
                                                   have q38 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |p i| 1 Cash.Proof.eps))
                                                   have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q37 q38
                                                   have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 (bound i)
                                                   have q42 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q43 := Cash.Proof.both _ _ _ _ _ _ _ q42 q36 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                   have q45 := fun (q1 : ¬p i + b ≤ b + R) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 (Cash.Proof.negLE _ _ _ q1) :); have q41 := (Cash.Proof.hadd _ _ _ _ _ q35 q40
                                                     (@Cash.Proof.right0 ℝ _ _ _ _ q28 _ (@Cash.Proof.left1 ℝ _ q28 _ _ _ q28 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ q28)) (@Cash.Proof.aj ℝ _ q28 _)) :);
                                                     have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q41 q43 :); (Cash.Proof.hfalse q44 :)
                                                   exact Classical.byContradiction q45)⟩
  refine ⟨_,b,?_,amp,?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q3 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
     have q4 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q3
     have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q5
     have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q6 q7
     have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 d1
     have q10 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
     have q12 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q4 q9 (Cash.Proof.right0 _ _ _ _ _ q10 q11)
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     let q14 := Cash.Proof.pre R 1 Cash.Proof.eps
     have q15 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
     have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q13 q15
     have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 r
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q14) rfl
     have q19 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q14)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
     have q21 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.aj ℝ _ _ _)
     have q22 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q12 q17 q21
     have q23 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normMul ℝ _ _ R _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _))
       (@Cash.Proof.normAtom ℝ q2 R) q21) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q24 := @Cash.Proof.aLeaf ℝ q2 q14 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q25 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q14)
     let q26 := Cash.Proof.pre (d K) 1 q14
     have q27 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q14)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
     have q28 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q24 q25) q27
     have q29 := Cash.Proof.normAdd _ _ _ _ _ q23 (@Cash.Proof.normAtom ℝ q2 R) q28
     have q30 := @Cash.Proof.cLeaf ℝ q2 q14 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q31 := Cash.Proof.both _ _ _ _ _ _ _ q5 q30 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q32 := @Cash.Proof.cLeaf ℝ q2 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q29 q33) (@Cash.Proof.azl ℝ _ _)
     have q37 := @Cash.Proof.aLeaf ℝ q2 q14 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q38 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
     have q41 := fun (q1 : ¬0 < b + R) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 (Cash.Proof.negLT _ _ _ q1) :); have q36 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q35
       (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q5 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q39 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q36 q17 (Cash.Proof.left0 _ _ _ _ _ q37 q38) :);
       have q40 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q22 q39 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) q32 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q40 :)
     exact Classical.byContradiction q41)
  intro i
  unfold tint
  split
  · exact hue_one K
  have pos : 0 < p i + b := by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 qi2 _
                                let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre R 1 Cash.Proof.eps)
                                have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q3 rfl
                                have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q3) rfl
                                have q6 := Cash.Proof.mulL _ _ _ _ _ _ q4 q5 (@Cash.Proof.aj ℝ _ _ _)
                                have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 R) q6
                                have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q7 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) q8 (@Cash.Proof.ajs ℝ _ _ _)
                                have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q10
                                have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 (Cash.Proof.pre R 1 Cash.Proof.eps)))
                                have q14 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q10 q12) q13
                                have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 (Cash.Proof.pre R 1 Cash.Proof.eps))))
                                  (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (p i) 1 Cash.Proof.eps))
                                have q16 := Cash.Proof.normSub _ _ _ _ _ q9 q11 (Cash.Proof.left0 _ _ _ _ _ q14 q15)
                                have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 (And.left (amp i))
                                have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (p i) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q20 := Cash.Proof.both _ _ _ _ _ _ _ q10 q19 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (d K) 1 (Cash.Proof.pre R 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q23 := Cash.Proof.both _ _ _ _ _ _ _ q22 q18 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q9 q23) (@Cash.Proof.azl ℝ _ _)
                                have q26 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                have q27 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d K) 1 (Cash.Proof.pre R 1 Cash.Proof.eps)))
                                have q28 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q10 q26) q27
                                have q29 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d K) 1 (Cash.Proof.pre R 1 Cash.Proof.eps))))
                                  (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (p i) 1 Cash.Proof.eps))
                                have q32 := fun (q1 : ¬0 < p i + b) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (Cash.Proof.negLT _ _ _ q1) :); have q30 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2
                                  (⟨1, 0, 0⟩) rfl) q25 (Cash.Proof.right0 _ _ _ _ _ q28 q29) :); have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q17 q30 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q19 q21
                                  (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) q18 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q31 :)
                                exact Classical.byContradiction q32)
  constructor
  · rw [le_div_iff₀ pos, neg_mul, neg_le, le_inv_mul_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1 qi2 _
                                                               let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                               let q3 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
                                                               have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q4
                                                               have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                                               have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                                                               have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q9
                                                               have q11 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                               have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q10 q11
                                                               have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 d1
                                                               have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                                               have q15 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q13 (Cash.Proof.right0 _ _ _ _ _ q9 q14)
                                                               have q16 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q18 := fun (q1 : ¬0 < d K) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                                                 have q17 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q15 q16 :); (Cash.Proof.hfalse q17 :)
                                                               exact Classical.byContradiction q18))]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q3 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
     have q4 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q3
     have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q5
     let q7 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
     have q8 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q6 q8
     have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 d1
     have q11 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
     have q13 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q4 q10 (Cash.Proof.right0 _ _ _ _ _ q11 q12)
     let q14 := Cash.Proof.pre |p i| 1 Cash.Proof.eps
     have q15 := @Cash.Proof.cLeaf ℝ q2 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|p i|)) q15
     let q17 := Cash.Proof.pre R 1 Cash.Proof.eps
     have q18 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
     have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q16 q18
     have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (bound i)
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q17) rfl
     have q22 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q17)
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
     have q24 := Cash.Proof.mulL _ _ _ _ _ _ q21 q23 (@Cash.Proof.aj ℝ _ _ _)
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q14) rfl
     have q26 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q14)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
     have q28 := Cash.Proof.mulL _ _ _ _ _ _ q25 q27 (@Cash.Proof.ajs ℝ _ _ _)
     have q29 := Cash.Proof.mulR _ _ _ _ _ _ q24 q28 (@Cash.Proof.aj ℝ _ _ _)
     have q30 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q13 q20 q29
     let q31 := Cash.Proof.pre (p i) 1 Cash.Proof.eps
     have q32 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) q32
     have q34 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
     have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|p i|)) (Cash.Proof.normNeg _ _ _ q33 q34) (@Cash.Proof.ajs ℝ q2 q35 q36)
     have q38 := And.right (And.right (@Cash.Rules.abs_rule ℝ q2 (p i)))
     have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 (And.left q38)
     have q40 := Cash.Proof.preL (p i) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q7)
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
     have q42 := Cash.Proof.preR (d K) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q14)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
     have q44 := Cash.Proof.mulL _ _ _ _ _ _ q41 q43 (@Cash.Proof.ajs ℝ _ _ _)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q31) rfl
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q14) rfl
     have q47 := Cash.Proof.mulL _ _ _ _ _ _ q45 q46 (@Cash.Proof.aj ℝ q2 q36 q35)
     let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 q14)
     let q49 := Cash.Proof.pre (p i) 1 q7
     let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
     have q51 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node q36 q35) (Cash.Proof.node q48 q50)
     have q52 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q39 q13 (Cash.Proof.mulR _ _ _ _ _ _ q47 q44 q51)
     have q53 := Cash.Proof.preR (p i) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q7)
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
     have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q33 q54
     have q56 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normMul ℝ _ _ R _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _))
       (@Cash.Proof.normAtom ℝ q2 R) q24) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q57 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) q56 (@Cash.Proof.ajs ℝ _ q36 _)
     have q58 := @Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q59 := Cash.Proof.both _ _ _ _ _ _ _ q5 q58 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q60 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (d K) 1 q17) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q62 := Cash.Proof.both _ _ _ _ _ _ _ q61 q32 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q63 := Cash.Proof.normSub _ _ _ _ _ q55 (Cash.Proof.normNeg _ _ _ q57 q62) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q65 := Cash.Proof.left0 _ _ _ _ _ q32 (@Cash.Proof.azl ℝ q2 q35)
     have q66 := @Cash.Proof.cLeaf ℝ q2 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q67 := @Cash.Proof.left1 ℝ _ q48 q50 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) Cash.Proof.z q48 q66 (@Cash.Proof.azr ℝ q2 q48)
     have q68 := Cash.Proof.both _ _ _ _ _ _ _ q67 q65 (@Cash.Proof.aj ℝ q2 q48 q35)
     let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
     let q70 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q69
     let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d K) 1 q17)
     let q72 := Cash.Proof.node q48 q35
     have q73 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q70 q71) q72
     have q75 := Cash.Proof.right0 _ _ _ _ _ q5 (@Cash.Proof.azl ℝ q2 q69)
     let q76 := Cash.Proof.node q69 q71
     have q77 := @Cash.Proof.right0 ℝ _ q70 q71 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q69 q76 q75 (@Cash.Proof.aj ℝ q2 q69 q71)
     have q78 := Cash.Proof.right0 _ _ _ _ _ q77 (@Cash.Proof.aj ℝ q2 q76 q72)
     have q81 := fun (q1 : ¬d K * -p i ≤ p i + b) => have q64 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q63 (Cash.Proof.negLE _ _ _ q1) :); have q74 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q52 q64
       (Cash.Proof.right1 _ _ _ _ _ q68 q73) :); have q79 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q74 q78 :); have q80 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q30 q79
       (@Cash.Proof.both ℝ _ _ _ q76 q72 _ _ _ (@Cash.Proof.both ℝ _ _ _ q69 q71 _ _ _ q58 q60 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.both ℝ _ _ _ q48 q35 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
       (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q80 :)
     exact Classical.byContradiction q81)
  · rw [div_le_one pos]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q3 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
     have q4 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q3
     have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q5
     have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q6 q7
     have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 d1
     have q10 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
     have q12 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q4 q9 (Cash.Proof.right0 _ _ _ _ _ q10 q11)
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q14 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
     have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q13 q14
     have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 r
     have q17 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre R 1 Cash.Proof.eps)
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q17) rfl
     have q20 := Cash.Proof.mulL _ _ _ _ _ _ q18 q19 (@Cash.Proof.aj ℝ _ _ _)
     have q21 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q12 q16 q20
     have q22 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normMul ℝ _ _ R _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _))
       (@Cash.Proof.normAtom ℝ q2 R) q20) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q23 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) q22 (@Cash.Proof.ajs ℝ _ _ _)
     have q24 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (p i) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := Cash.Proof.both _ _ _ _ _ _ _ q5 q25 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (d K) 1 (Cash.Proof.pre R 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q29 := Cash.Proof.both _ _ _ _ _ _ _ q28 q24 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (p i)) (Cash.Proof.normNeg _ _ _ q23 q29) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q24 (@Cash.Proof.azr ℝ _ _))
     have q34 := fun (q1 : ¬p i ≤ p i + b) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (Cash.Proof.negLE _ _ _ q1) :); have q32 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q31
       (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q5 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q33 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q21 q32
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q25 q27 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q33 :)
     exact Classical.byContradiction q34)

attribute [local instance] ratGal

theorem Shadow.response [IsGalois ℚ K] {H R : ℝ} (shadow : Shadow K D A m H)
    (bound : ∀ i, |p i| ≤ R)
    (lim : ∀ {L B} (w : Wash L B) u, Tendsto (fun n => strike (w.stroke n) p u) atTop (𝓝 (z u))) :
    0 ≤ 2*H + energy K (residual A m z) := by
  obtain ⟨B,b,hB,amp,hue⟩ := background K bound
  let q (i) := p i + b
  have pos (i) : 0 < q i := zero_lt_one.trans_le (amp i).1
  have qb (i) : |q i| ≤ B := (abs_of_pos (pos i)).trans_le (amp i).2
  obtain ⟨rat,rh⟩ := shadow.line
  apply le_of_forall_pos_le_add
  intro η he
  obtain ⟨C,L,hc,hl,test⟩ := shadow.law (m+B) (η/2) (by (set_option backward.isDefEq.respectTransparency false in
                                                         let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                         have qq3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                         have qq4 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))
                                                         have qq5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast m)) qq3 qq4
                                                         have qq6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq5 (@Cash.Rules.natNonneg ℝ qq2 m)
                                                         have qq7 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq8 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq9 := Cash.Proof.both _ _ _ _ _ _ _ qq7 qq8 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                         have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ B _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast m)) (@Cash.Proof.normAtom ℝ _ B) (@Cash.Proof.ajs ℝ _ _ _)) qq9
                                                         have qq11 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                           (Nat.cast m) 1 Cash.Proof.eps)))
                                                         have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq10 qq11
                                                         have qq14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                         have qq15 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps))
                                                         have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 B) qq14 qq15
                                                         have qq17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq16 hB
                                                         have qq18 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have qq19 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))
                                                         have qq22 := fun (qq1 : ¬0 ≤ Nat.cast m + B) => have qq13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq12 (Cash.Proof.negLE _ _ _ qq1) :);
                                                           have qq20 := (Cash.Proof.hadd _ _ _ _ _ qq13 qq17 (Cash.Proof.left0 _ _ _ _ _ qq18 qq19) :); have qq21 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq6 qq20 qq8 :);
                                                           (Cash.Proof.hfalse qq21 :)
                                                         exact Classical.byContradiction qq22)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                     let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                     have qq4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                                                                     have qq5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq4
                                                                                                     let qq6 := Cash.Proof.pre η 1 Cash.Proof.eps
                                                                                                     have qq7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq3 qq6) rfl
                                                                                                     have qq8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 η) qq5 qq7
                                                                                                     have qq9 := @Cash.Proof.cLeaf ℝ qq3 qq6 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                                     have qq10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 η 2) qq8) qq9
                                                                                                     have qq11 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq6)
                                                                                                     have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq10 qq11
                                                                                                     have qq14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                                                     have qq15 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6)
                                                                                                     have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 η) qq14 qq15
                                                                                                     have qq17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq16 he
                                                                                                     have qq18 := Cash.Proof.hmul _ _ _ _ _ qq17 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl) qq7
                                                                                                     have qq19 := @Cash.Proof.cLeaf ℝ qq3 qq6 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                                     have qq21 := fun (qq1 : ¬0 < η / 2) => have qq13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq12 (Cash.Proof.negLT _ _ _ qq1) :);
                                                                                                       have qq20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq13 qq18 qq19 :); (Cash.Proof.hfalse qq20 :)
                                                                                                     exact Classical.byContradiction qq21))
  obtain ⟨w⟩ := wash hl B
  have qlim (v : Spectrum ℚ) :
      Tendsto (fun n => strike (w.stroke n) q v.z.im) atTop (𝓝 (z v.z.im)) := by
    unfold q
    simp_rw [strike_offset]
    have pr := w.probe (-v.z.im)
    rw [if_neg (neg_ne_zero.mpr (rat_frequency_ne v))] at pr
    simpa only [mul_zero,add_zero] using (lim w _).add (pr.const_mul (b:ℂ))

  have diff := (w.power_limit (z := z) rat shadow.shelf m qb qlim).sub
    (w.power_limit (z := z) rat shadow.shelf m bound (fun _ => lim w _))
  have total := (w.power_limit (z := z) rh shadow.shelf m bound (fun _ => lim w _)).add
    (diff.add (w.fee.const_mul (2*C*B^2)))
  rw [sub_self,mul_zero,add_zero,add_zero] at total
  apply ge_of_tendsto ((total.const_add (2*H)).add_const η)
  filter_upwards [w.ready] with n ready
  have amount := train_amount (p := q) ready amp shadow.low
  specialize test ready.1 (.inr ⟨rat,rh⟩) amount (tint p q) (fun i _ => hue i)
  have pw := power_bound rat rh A (w.stroke n).times _ (tint p q)
    (fun i _ => hue i) (if_pos rfl) amount.low
  rw [tint_train _ _ _ pos] at pw
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 _
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq3 := (w.stroke n).times
   let qq4 := power K A qq3 (train m (w.stroke n) p)
   let qq5 := train m (w.stroke n) q
   let qq6 := power ℚ A qq3 qq5
   let qq7 := power ℚ A qq3 (train m (w.stroke n) p)
   let qq8 := energyFee qq3 (w.stroke n).wt
   let qq9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq9) (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
   have qq11 := @Cash.Proof.azr ℝ qq9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
   have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 C) qq10 qq11
   have qq13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq12 hc
   have qq14 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq9 B)
   have qq15 := Cash.Proof.preB B _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq9 Cash.Proof.eps)
   have qq16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq15 rfl
   let qq17 := Cash.Proof.pre qq8 1 Cash.Proof.eps
   have qq18 := Cash.Proof.preL B _ _ _ 2 (@Cash.Proof.epsL ℝ qq9 qq17)
   have qq19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq18 (@Eq.refl Bool true)
   have qq20 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq14 qq16) (@Cash.Proof.normAtom ℝ qq9 qq8) qq19
   let qq21 := energyFee qq3 qq5
   let qq22 := Cash.Proof.pre qq21 1 Cash.Proof.eps
   have qq23 := @Cash.Proof.cLeaf ℝ qq9 qq22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq21) qq23
   let qq25 := Cash.Proof.pre B 2 qq17
   have qq26 := @Cash.Proof.ajs ℝ qq9 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq25) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq22)
   have qq27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq20 qq24 qq26) (train_fee m (@And.left _ _ ready) qb)
   have qq28 := @Cash.Proof.preL ℝ _ C Cash.Proof.eps qq22 qq22 1 (@Cash.Proof.epsL ℝ qq9 qq22)
   have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq28 (@Eq.refl Bool true)
   have qq30 := @Cash.Proof.preL ℝ _ C Cash.Proof.eps qq25 qq25 1 (@Cash.Proof.epsL ℝ qq9 qq25)
   have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq30 (@Eq.refl Bool true)
   let qq32 := Cash.Proof.pre C 1 qq22
   let qq33 := Cash.Proof.pre C 1 qq25
   have qq34 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq32) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq33)
   have qq35 := Cash.Proof.hmul _ _ _ _ _ qq13 qq27 (Cash.Proof.mulR _ _ _ _ _ _ qq29 qq31 qq34)
   have qq36 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 (down K A m)) (@Cash.Proof.normAtom ℝ qq9 H) (@Cash.Proof.aj ℝ _ _ _)
   have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq28 rfl
   let qq38 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq32
   have qq39 := @Cash.Proof.normMul ℝ _ C qq21 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq22) qq38 (@Cash.Proof.normAtom ℝ qq9 C) (@Cash.Proof.normAtom ℝ qq9 qq21) qq37
   let qq40 := Cash.Proof.pre (down K A m) 1 Cash.Proof.eps
   let qq41 := Cash.Proof.pre H 1 Cash.Proof.eps
   let qq42 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq41
   let qq43 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq40) qq42
   have qq44 := Cash.Proof.normAdd _ _ _ _ _ qq36 qq39 (@Cash.Proof.ajs ℝ qq9 qq43 qq38)
   let qq45 := payPairs qq3 qq5 (ideal K A (tint p q))
   let qq46 := Cash.Proof.pre qq45 1 Cash.Proof.eps
   let qq47 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq46
   have qq48 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.node qq38 qq47) qq43
   have qq49 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq9 qq38 qq47) qq48
   have qq50 := Cash.Proof.normAdd _ _ _ _ _ qq44 (@Cash.Proof.normAtom ℝ qq9 qq45) qq49
   have qq51 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 Cash.Proof.eps) rfl
   have qq52 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq9 2) qq51
   let qq53 := Cash.Proof.pre η 1 Cash.Proof.eps
   have qq54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq9 qq53) rfl
   have qq55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 η) qq52 qq54
   have qq56 := Cash.Proof.normAdd _ _ _ _ _ qq50 (Eq.trans (@Cash.Rules.div_rule ℝ qq9 η 2) qq55) (@Cash.Proof.left1 ℝ _ _ qq43 _ _ _ (@Cash.Proof.left0 ℝ _ _ qq42 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ qq42))
     (@Cash.Proof.aj ℝ _ _ _))
   have qq57 := Cash.Proof.normSub _ _ _ _ _ qq56 qq10 (@Cash.Proof.azr ℝ _ _)
   have qq58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq57 test
   have qq59 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 (down K A m)) (@Cash.Proof.normAtom ℝ qq9 qq45) (@Cash.Proof.ajs ℝ _ _ qq47)
   have qq60 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq46) (@Eq.refl Bool true)
   have qq61 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq40) rfl
   let qq62 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq46
   have qq63 := @Cash.Proof.aj ℝ qq9 qq62 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq40)
   have qq64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq9 2) qq59 (Cash.Proof.mulR _ _ _ _ _ _ qq60 qq61 qq63)
   have qq65 := @Cash.Proof.cLeaf ℝ qq9 qq46 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq66 := @Cash.Proof.cLeaf ℝ qq9 qq40 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let qq67 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq46
   let qq68 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq40
   have qq69 := @Cash.Proof.both ℝ _ qq62 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq40) qq67 qq68 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq65 qq66 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
   let qq70 := Cash.Proof.pre qq6 1 Cash.Proof.eps
   let qq71 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq70
   let qq72 := Cash.Proof.pre qq4 1 Cash.Proof.eps
   let qq73 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq72
   have qq74 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq6) (@Cash.Proof.normAtom ℝ qq9 qq4) (@Cash.Proof.aj ℝ qq9 qq71 qq73)
   let qq75 := Cash.Proof.pre qq7 1 Cash.Proof.eps
   have qq76 := @Cash.Proof.cLeaf ℝ qq9 qq75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq7) qq76
   let qq78 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq75
   have qq79 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.node qq71 qq73) qq78
   let qq80 := Cash.Proof.node qq67 qq73
   have qq81 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq9 qq73 qq67) (@Cash.Proof.aj ℝ qq9 qq71 qq80)
   have qq82 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.node qq71 qq80) (Cash.Proof.node qq68 qq78)
   have qq83 := Cash.Proof.both _ _ _ _ _ _ _ qq81 (@Cash.Proof.ajs ℝ qq9 qq78 qq68) qq82
   have qq84 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq74 qq77 qq79) (Cash.Proof.normNeg _ _ _ qq64 qq69) qq83
   have qq85 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq84 pw
   have qq86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq9 qq70) (@Eq.refl Bool true)
   have qq87 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq46) (@Eq.refl Bool true)
   have qq88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq9 qq72) (@Eq.refl Bool true)
   let qq89 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq46
   let qq90 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq72
   have qq91 := Cash.Proof.mulL _ _ _ _ _ _ qq87 qq88 (@Cash.Proof.aj ℝ qq9 qq89 qq90)
   let qq92 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq70
   let qq93 := Cash.Proof.node qq89 qq90
   have qq94 := Cash.Proof.mulL _ _ _ _ _ _ qq86 qq91 (@Cash.Proof.aj ℝ qq9 qq92 qq93)
   have qq95 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq40) rfl
   have qq96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq9 qq75) (@Eq.refl Bool true)
   let qq97 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq75
   have qq98 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq40) qq97
   have qq99 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.node qq92 qq93) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq40) qq97)
   have qq100 := Cash.Proof.mulL _ _ _ _ _ _ qq94 (Cash.Proof.mulL _ _ _ _ _ _ qq95 qq96 qq98) qq99
   have qq101 := Cash.Proof.hmul _ _ _ _ _ qq85 (@Cash.Proof.hpos ℝ qq9 (⟨1, 0, 1⟩) rfl) qq100
   have qq102 := @Cash.Proof.cLeaf ℝ qq9 qq46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq103 := @Cash.Proof.right0 ℝ _ qq89 qq90 qq47 Cash.Proof.z qq90 qq102 (@Cash.Proof.azl ℝ qq9 qq90)
   let qq104 := Cash.Proof.node qq38 qq92
   have qq105 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq9 qq38 qq92) qq103 (@Cash.Proof.aj ℝ qq9 qq104 qq90)
   have qq106 := @Cash.Proof.cLeaf ℝ qq9 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq107 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq53
   have qq108 := Cash.Proof.left1 _ _ _ _ _ qq106 (@Cash.Proof.azr ℝ qq9 qq107)
   let qq109 := Cash.Proof.node qq42 qq97
   have qq110 := Cash.Proof.both _ _ _ _ _ _ _ qq108 (@Cash.Proof.aj ℝ qq9 qq42 qq97) (@Cash.Proof.aj ℝ qq9 qq107 qq109)
   have qq111 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.node qq104 qq90) (Cash.Proof.node qq107 qq109)
   have qq112 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq58 qq101 (Cash.Proof.both _ _ _ _ _ _ _ qq105 qq110 qq111)
   have qq113 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq41) rfl
   have qq114 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq9 2) (@Cash.Proof.normAtom ℝ qq9 H) qq113
   have qq115 := @Cash.Proof.epsL ℝ qq9 (Cash.Proof.pre C 1 Cash.Proof.eps)
   have qq116 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq115 rfl
   have qq117 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq9 2) (@Cash.Proof.normAtom ℝ qq9 C) qq116
   have qq118 := @Cash.Proof.epsL ℝ qq9 (Cash.Proof.pre B 2 Cash.Proof.eps)
   have qq119 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 qq118) rfl
   have qq120 := Cash.Proof.normMul _ _ _ _ _ qq117 (Cash.Proof.powDouble _ _ _ _ qq14 qq16) qq119
   have qq121 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 qq18) rfl
   let qq122 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq33
   have qq123 := @Cash.Proof.normMul ℝ _ (2 * C * B ^ 2) qq8 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre B 2 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq17) qq122 qq120 (@Cash.Proof.normAtom ℝ qq9 qq8) qq121
   have qq124 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub ℝ _ qq6 qq7 qq71 qq78 _ (@Cash.Proof.normAtom ℝ qq9 qq6) qq77 (@Cash.Proof.aj ℝ _ qq71 qq78)) qq123 (@Cash.Proof.left0 ℝ _ qq71 qq78 qq122 _ _
     (@Cash.Proof.aj ℝ _ qq71 qq122) (@Cash.Proof.aj ℝ _ _ qq78))
   have qq125 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq4) qq124 (@Cash.Proof.right0 ℝ _ _ qq78 qq73 _ _ (@Cash.Proof.right1 ℝ _ qq71 qq122 qq73 _ _ (@Cash.Proof.aj ℝ _ qq73 qq122) (@Cash.Proof.aj ℝ _ qq71 _))
     (@Cash.Proof.aj ℝ _ _ qq78))
   have qq126 := Cash.Proof.normAdd _ _ _ _ _ qq114 qq125 (@Cash.Proof.right1 ℝ _ _ qq78 _ _ _ (@Cash.Proof.aj ℝ _ _ qq78) (@Cash.Proof.aj ℝ _ _ _))
   have qq127 := Cash.Proof.normAdd _ _ _ _ _ qq126 (@Cash.Proof.normAtom ℝ qq9 η) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq128 := @Cash.Proof.cLeaf ℝ qq9 qq70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq129 := @Cash.Proof.cLeaf ℝ qq9 qq72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq130 := @Cash.Proof.cLeaf ℝ qq9 qq33 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq131 := @Cash.Proof.both ℝ _ qq73 qq122 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq72) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq33) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq129 qq130 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
   have qq132 := Cash.Proof.both _ _ _ _ _ _ _ qq128 qq131 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
   have qq133 := @Cash.Proof.cLeaf ℝ qq9 qq53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq134 := @Cash.Proof.cLeaf ℝ qq9 qq41 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq135 := @Cash.Proof.cLeaf ℝ qq9 qq75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq136 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ qq41) qq78 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq41) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq75) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq134 qq135 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
   have qq137 := Cash.Proof.both _ _ _ _ _ _ _ qq133 qq136 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
   have qq138 := Cash.Proof.both _ _ _ _ _ _ _ qq132 qq137 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
   have qq139 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq9) (Cash.Proof.normNeg _ _ _ qq127 qq138) (@Cash.Proof.azl ℝ _ _)
   have qq141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq9 qq70) rfl
   have qq142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq9 qq72) rfl
   have qq143 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq33) (@Eq.refl Bool true)
   let qq144 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq72
   let qq145 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq33
   have qq146 := Cash.Proof.mulL _ _ _ _ _ _ qq142 qq143 (@Cash.Proof.aj ℝ qq9 qq144 qq145)
   let qq147 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq70
   have qq148 := @Cash.Proof.aj ℝ qq9 qq147 (Cash.Proof.node qq144 qq145)
   have qq149 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq9 qq53) rfl
   have qq150 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq41) rfl
   have qq151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq9 qq75) rfl
   let qq152 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq41
   let qq153 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq75
   have qq154 := Cash.Proof.mulL _ _ _ _ _ _ qq150 qq151 (@Cash.Proof.aj ℝ qq9 qq152 qq153)
   let qq155 := Cash.Proof.node qq152 qq153
   have qq156 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq53) qq155
   have qq157 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq141 qq146 qq148) (Cash.Proof.mulL _ _ _ _ _ _ qq149 qq154 qq156) (@Cash.Proof.aj ℝ _ _ _)
   have qq159 := @Cash.Proof.cLeaf ℝ qq9 qq53 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have qq160 := @Cash.Proof.cLeaf ℝ qq9 qq41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq161 := @Cash.Proof.cLeaf ℝ qq9 qq75 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have qq162 := @Cash.Proof.both ℝ _ qq42 qq97 qq152 qq153 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq160 qq161 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
   have qq163 := @Cash.Proof.both ℝ _ qq107 qq109 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq53) qq155 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq159 qq162 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
   have qq164 := @Cash.Proof.cLeaf ℝ qq9 qq70 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have qq165 := @Cash.Proof.left1 ℝ _ qq38 qq92 qq147 Cash.Proof.z qq38 qq164 (@Cash.Proof.azr ℝ qq9 qq38)
   have qq166 := @Cash.Proof.cLeaf ℝ qq9 qq72 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have qq167 := @Cash.Proof.right0 ℝ _ qq144 qq145 qq90 Cash.Proof.z qq145 qq166 (@Cash.Proof.azl ℝ qq9 qq145)
   have qq168 := @Cash.Proof.both ℝ _ qq104 qq90 qq147 (Cash.Proof.node qq144 qq145) qq38 qq145 (Cash.Proof.node qq38 qq145) qq165 qq167 (@Cash.Proof.aj ℝ qq9 qq38 qq145)
   have qq169 := @Cash.Proof.azr ℝ qq9 (Cash.Proof.node qq38 qq145)
   have qq172 := fun (qq1 : ¬0 ≤ 2 * H + (qq4 + (qq6 - qq7 + 2 * C * B ^ 2 * qq8)) + η) => have qq140 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq139 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq158 := (Cash.Proof.hmul _ _ _ _ _ qq140
     (@Cash.Proof.hpos ℝ qq9 (⟨1, 0, 1⟩) rfl) qq157 :); have qq170 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq112 qq158 (Cash.Proof.both _ _ _ _ _ _ _ qq168 qq163 qq169) :);
     have qq171 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq35 qq170 (@Cash.Proof.both ℝ _ _ _ qq38 qq145 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq32 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq33 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)) :); (Cash.Proof.hfalse qq171 :)
   exact Classical.byContradiction qq172)

open scoped ComplexConjugate

lemma emitter (s : Finset ℝ) (symm : ∀ u ∈ s, -u ∈ s)
    (c : ℝ → ℂ) (neg : ∀ u, c (-u) = conj (c u)) :
    ∃ (R : ℝ) (p : ℝ → ℝ), (∀ i, |p i| ≤ R) ∧
      ∀ {L B} (w : Wash L B) u, Tendsto (fun n => strike (w.stroke n) p u) atTop
        (𝓝 (if u ∈ s then c u else 0)) := by
  let f (i : ℝ) := ∑ u ∈ s, c u * tone u i
  let p (i : ℝ) := (f i).re
  have eq (i) : (p i : ℂ) = f i := by
    apply Complex.conj_eq_iff_re.mp
    unfold f
    rw [map_sum]
    exact Finset.sum_nbij' (fun u => -u) (fun u => -u) symm symm
      (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun u _ => by rw [map_mul,neg,tone_neg])
  refine ⟨∑ u ∈ s, ‖c u‖, p, ?_, ?_⟩
  · intro i
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_sum_le ..).trans
    simp [norm_tone]
  intro L B w u
  have dec (a : Stroke) :
      strike a p u = ∑ v ∈ s, c v * a.probe (v-u) := by
    simp_rw [strike, eq, f, Finset.sum_mul, Stroke.probe, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [sub_eq_add_neg, tone_add]; ac_rfl
  simp_rw [dec]
  have t := tendsto_finsetSum s (fun v _ => (w.probe (v-u)).const_mul (c v))
  simpa [sub_eq_zero,mul_ite] using t

theorem Shadow.resolve [IsGalois ℚ K] {H : ℝ} (shadow : Shadow K D A m H) : 0 ≤ H := by
  let c (u) := -(m * flash A (center u)) / flash refBand (center u)
  have neg (u) : c (-u) = conj (c u) := by
    simp [c,center_neg,flash_conj]
  let sweep (s : Finset ℝ) := s ∪ s.image (fun u => -u)
  have symm (s) (u) (h : u ∈ sweep s) : -u ∈ sweep s := by
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp h with h|h
    · exact .inr (Finset.mem_image_of_mem _ h)
    · obtain ⟨v,vh,rfl⟩ := Finset.mem_image.mp h
      exact .inl (by rwa [neg_neg])
  let z (s : Finset ℝ) u := if u ∈ sweep s then c u else 0
  have kill (s) (u) (h : u ∈ sweep s) : residual A m (z s) u = 0 := by
    simp only [residual,z,if_pos h,c, div_mul_cancel₀ _ (flash_center_ne _ _),
      add_neg_cancel]
  have lim (w : Spectrum K) :
      Tendsto (fun s => residual A m (z s) w.z.im) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_finset_mem_atTop w.z.im] with s hs
    exact (kill s _ (Finset.mem_union_left _ hs)).symm
  have cost (s u) : ‖residual A m (z s) u‖ ≤ m * (2*D) + 0 * (2*D) := by
    by_cases h : u ∈ sweep s
    · rw [kill s u h, norm_zero]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 _
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))
       have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast m)) q4 q5
       have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℝ q3 m)
       have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
       have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl) q8
       have q10 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
       have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 10) q10
       have q12 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
       have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q11 q12
       have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (Shelf.large (@shelf _ _ qi2 _ _ _ _ shadow))
       have q15 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
       have q16 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 q14 (Cash.Proof.right0 _ _ _ _ _ q10 q15)
       have q17 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre D 1 Cash.Proof.eps)
       have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q17) rfl
       have q19 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q7 q16 q18
       have q20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q17 rfl
       have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 D) q20
       have q22 := @Cash.Proof.mzl ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
       have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q21 q22
       have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q17) rfl
       have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast m)) q21 q24
       let q26 := Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre D 1 Cash.Proof.eps)
       have q27 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ q26)
       have q28 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q29 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q25 q23 q27) q28
       have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q29 (@Cash.Proof.azl ℝ _ _)
       have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q26) rfl
       have q34 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q36 := fun (q1 : ¬0 ≤ Nat.cast m * (2 * D) + 0 * (2 * D)) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q33 := (Cash.Proof.hmul _ _ _ _ _ q31 (@Cash.Proof.hpos ℝ q3
         (⟨1, 0, 1⟩) rfl) q32 :); have q35 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q19 q33 q34 :); (Cash.Proof.hfalse q35 :)
       exact Classical.byContradiction q36)
    · exact residual_bound shadow.shelf (by simp [z,h]) m
  have e := energy_limit K (Eventually.of_forall cost) (z := fun _ => 0) lim
  rw [energy_zero] at e
  have nn : 0 ≤ 2*H + 0 := by
    apply ge_of_tendsto' (e.const_add _)
    intro s
    obtain ⟨R,p,bound,emit⟩ := emitter (sweep s) (symm s) c neg
    exact shadow.response bound emit
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q3 := Cash.Proof.pre H 1 Cash.Proof.eps
   have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q3) rfl
   have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 H) q4
   have q6 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ q3)
   have q7 := Cash.Proof.normAdd _ _ _ _ _ q5 (@Cash.Proof.normZero ℝ q2) q6
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q8 q6) nn
   have q10 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 H) q10
   have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q11 q12
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
   have q17 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q19 := fun (q1 : ¬0 ≤ H) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); have q16 := (Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q15 :);
     have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q16 q17 :); (Cash.Proof.hfalse q18 :)
   exact Classical.byContradiction q19)

variable [Spectrum.WAPI]
    {F : Type} [Field F] [NumberField F] {S : Scene}

theorem destruction (P : Setup F S) [Laws P] [Harvest P] [Rebates P] :
    Destruction P where
  caps := caps P
  eliminate ι coarse := by
    have h := fade coarse
    obtain ⟨_,_,_,_,shadow⟩ := h.shadow coarse
    exact ⟨h.close (fun _ _ _ _ => Shadow.resolve), effective shadow.line.1⟩

end OAI.NumberTheory.RankCircuits.DES
