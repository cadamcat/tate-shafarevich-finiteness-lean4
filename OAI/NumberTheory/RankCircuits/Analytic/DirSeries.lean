-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.NumberTheory.RankCircuits.Analytic.PNT
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.SmoothSeries
public import OAI.NumberTheory.RankCircuits.Cash

/-! Series over prime powers in the half-plane of absolute convergence. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DirSeries


open PNT Set Filter
open scoped Topology

abbrev PP := Nat.Primes × ℕ+

namespace PP

variable (q : PP)

abbrev p := q.1
abbrev k := q.2.val
lemma k_pos : 0 < q.k := q.2.property

def y : ℝ := q.k * logp q.p

lemma y_pos : 0 < q.y :=
  mul_pos (by exact_mod_cast q.k_pos) (logp_pos q.p)

end PP

/-- Absolute convergence parameter (real). -/
def Abs (c : PP → ℂ) (σ : ℝ) : Prop :=
  Summable fun q ↦ ‖c q‖ * Real.exp (-σ * q.y)

variable {c : PP → ℂ} {σ τ : ℝ}

lemma summable_prime (h : 1 < σ) :
    Summable fun p : Nat.Primes ↦ Real.exp (-σ * logp p) := by
  refine ((Real.summable_one_div_nat_rpow.mpr h).comp_injective
    (Subtype.val_injective (p := Nat.Prime))).congr fun p ↦ ?_
  dsimp
  rw [one_div, Real.rpow_def_of_pos (by exact_mod_cast p.property.pos), ← Real.exp_neg]
  congr 1
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := -(Real.log (Nat.cast p.val) * σ)
   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre σ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 σ) q5
   have q7 := @Cash.Proof.normAtom ℝ q4 (Real.log (Nat.cast p.val))
   have q8 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre σ 1 Cash.Proof.eps)
   have q9 := Cash.Proof.preR (Real.log (Nat.cast p.val)) _ _ _ 1 q8
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q9 rfl
   have q11 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre σ 1 Cash.Proof.eps)
   have q12 := Cash.Proof.preL (Real.log (Nat.cast p.val)) _ _ _ 1 q11
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
   have q14 := Cash.Proof.normMul _ _ _ _ _ q7 (@Cash.Proof.normAtom ℝ q4 σ) q13
   have q15 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Real.log (Nat.cast p.val)) 1 (Cash.Proof.pre σ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Real.log (Nat.cast p.val)) 1 (Cash.Proof.pre σ 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q17 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q14 q15) q16
   have q18 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q6 q7 q10) q17 q16
   have q19 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (-σ * logp p)) => Cash.Proof.certify _ _ _ _ q18 q3
   have q22 := fun (q20 : Cash.Proof.cmp Cash.Proof.Kind.gt (-σ * logp p) q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (Cash.Proof.normNeg _ _ _ q14 q15) (@Cash.Proof.normNeg ℝ _ _ _ _
     (Cash.Proof.normMul _ _ _ _ _ q6 q7 q10) q16) q16) q20
   have q24 := @Cash.Proof.mzl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q25 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q4) q24
   have q27 := fun (q23 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q26 := (Cash.Proof.hadd _ _ _ _ _ q23 q25 (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q26 :)
   have q30 := fun (q1 : ¬q2 = -σ * logp p) => have q28 := (Or.resolve_left (Or.imp q19 q22 (Cash.Proof.neCases _ _ _ q1)) q27 :); have q29 := (Cash.Proof.hadd _ _ _ _ _ q28 (@Cash.Proof.hz ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :);
     (Cash.Proof.hfalse q29 :)
   exact Classical.byContradiction q30)

lemma summable_geo {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable fun n : ℕ+ ↦ Real.exp (-a * (n.val - b)) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  refine ((h.mul_right (Real.exp (a*b))).comp_injective
    (show Function.Injective (fun n : ℕ+ ↦ n.val) from Subtype.val_injective)).congr fun n ↦ ?_
  dsimp
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (PNat.val n)
   let q3 := q2 * -a + a * b
   let q4 := -a * (q2 - b)
   let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q7 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q7
   have q9 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre b 1 Cash.Proof.eps)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q9) rfl
   have q11 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q11) rfl
   have q13 := Cash.Proof.mulR _ _ _ _ _ _ q10 q12 (@Cash.Proof.aj ℝ _ _ _)
   have q14 := Cash.Proof.normMul _ _ _ _ _ q8 (@Cash.Proof.normSub ℝ _ q2 b _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ b _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q13
   have q15 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q15) rfl
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q8 q16
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q9) rfl
   have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 b) q18
   have q20 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre a 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre b 1 Cash.Proof.eps)))
   have q21 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 (Cash.Proof.pre b 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 (Cash.Proof.pre a 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q24 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q17 q19 q20) q23
   have q26 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q24 q23) q5
   have q29 := fun (q27 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q3 q4 _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q17 q19 q20) (@Cash.Proof.normNeg ℝ _ q4 _ _ q14 q23) q23) q27
   have q31 := @Cash.Proof.mzl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q32 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q6) q31
   have q34 := fun (q30 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q33 := (Cash.Proof.hadd _ _ _ _ _ q30 q32 (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q33 :)
   have q37 := fun (q1 : ¬q3 = q4) => have q35 := (Or.resolve_left (Or.imp q26 q29 (Cash.Proof.neCases _ _ _ q1)) q34 :); have q36 := (Cash.Proof.hadd _ _ _ _ _ q35 (@Cash.Proof.hz ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :);
     (Cash.Proof.hfalse q36 :)
   exact Classical.byContradiction q37)

lemma abs_of_power_bound (b : ℝ) (hs : 0 < σ) (hb : 1 < σ * b) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ q, c q ≠ 0 → b ≤ q.k ∧ ‖c q‖ ≤ C) : Abs c σ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (((summable_prime hb).mul_of_nonneg
    (summable_geo (mul_pos hs hl) b)
    (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)).mul_left C).of_nonneg_of_le
      (fun q ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) fun q ↦ ?_
  rw [← Real.exp_add]
  by_cases h : c q = 0
  · rw [h, norm_zero, zero_mul]
    positivity
  obtain ⟨hk,hc'⟩ := hc q h
  refine mul_le_mul hc' (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC
  have hlp : Real.log 2 ≤ logp q.p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast q.p.property.two_le)
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := logp q.1
   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq6 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre σ 1 Cash.Proof.eps))
   have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 σ) qq5 qq6
   have qq8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq7 hs
   have qq9 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (Real.log 2) 1 Cash.Proof.eps)
   have qq10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL σ _ _ _ 1 qq9) rfl
   have qq11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq5 (@Cash.Proof.azr ℝ _ _)) hl
   have qq12 := @Cash.Proof.normAtom ℝ qq4 (Nat.cast (PNat.val q.2))
   have qq13 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 b) qq13
   have qq15 := Cash.Proof.normSub _ _ _ _ _ qq12 qq14 (@Cash.Proof.ajs ℝ _ _ _)
   have qq16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq15 hk
   have qq17 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre (Real.log 2) 1 Cash.Proof.eps)
   have qq18 := Cash.Proof.preL σ _ _ _ 1 (Cash.Proof.preR b _ _ _ 1 qq17)
   have qq19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq18 rfl
   let qq20 : ℝ := Cash.Proof.pre (Nat.cast (PNat.val q.2)) 1 Cash.Proof.eps
   have qq21 := Cash.Proof.preL (Real.log 2) _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq20)
   have qq22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL σ _ _ _ 1 qq21) (@Eq.refl Bool true)
   have qq23 := Cash.Proof.mulR _ _ _ _ _ _ qq19 qq22 (@Cash.Proof.aj ℝ _ _ _)
   have qq24 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq8 qq11 qq10) qq16 qq23
   have qq25 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Real.log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Real.log 2)) qq25
   let qq27 := Cash.Proof.pre qq2 1 Cash.Proof.eps
   have qq28 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq27) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log 2) 1 Cash.Proof.eps))
   have qq29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq26 qq28
   have qq30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq29 hlp
   have qq31 := Cash.Proof.preL b _ _ _ 1 (Cash.Proof.preR qq2 _ _ _ 1 qq17)
   have qq32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL σ _ _ _ 1 qq31) (@Eq.refl Bool true)
   have qq33 := Cash.Proof.preB (Real.log 2) _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
   have qq34 := Cash.Proof.preL σ _ _ _ 1 (Cash.Proof.preL b _ _ _ 1 qq33)
   have qq35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq34 rfl
   have qq36 := Cash.Proof.mulR _ _ _ _ _ _ qq32 qq35 (@Cash.Proof.aj ℝ _ _ _)
   let qq37 := Cash.Proof.pre (Real.log 2) 1 qq20
   have qq38 := Cash.Proof.preR qq2 _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq37)
   have qq39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL σ _ _ _ 1 qq38) (@Eq.refl Bool true)
   have qq40 := Cash.Proof.preB (Real.log 2) _ _ _ 1 1 (@Cash.Proof.epsR ℝ qq4 qq20)
   have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL σ _ _ _ 1 qq40) (@Eq.refl Bool true)
   have qq42 := Cash.Proof.mulR _ _ _ _ _ _ qq39 qq41 (@Cash.Proof.ajs ℝ _ _ _)
   have qq43 := Cash.Proof.mulL _ _ _ _ _ _ qq36 qq42 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq44 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq24 qq30 qq43
   have qq45 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre σ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 σ) qq45
   have qq47 := Cash.Proof.preR qq2 _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq20)
   have qq48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq47 rfl
   have qq49 := Cash.Proof.normMul _ _ _ _ _ qq12 (@Cash.Proof.normAtom ℝ qq4 qq2) qq48
   let qq50 := Cash.Proof.pre qq2 1 qq20
   have qq51 := Cash.Proof.preL σ _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq50)
   have qq52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq51 (@Eq.refl Bool true)
   have qq53 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre b 1 Cash.Proof.eps)
   have qq54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL σ _ _ _ 1 qq53) rfl
   have qq55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 σ) (@Cash.Proof.normAtom ℝ qq4 b) qq54
   have qq56 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre σ 1 (Cash.Proof.pre b 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq57 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq27)
   have qq58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL σ _ _ _ 1 qq57) rfl
   have qq59 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq55 qq56) (@Cash.Proof.normAtom ℝ qq4 qq2) qq58
   have qq60 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre σ 1 (Cash.Proof.pre (Real.log 2) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ σ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 σ) (@Cash.Proof.normAtom ℝ qq4 (Real.log 2)) qq10) qq60
   have qq62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq18 rfl
   have qq63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL σ _ _ _ 1 qq21) rfl
   let qq64 := Cash.Proof.pre σ 1 (Cash.Proof.pre b 1 (Cash.Proof.pre (Real.log 2) 1 Cash.Proof.eps))
   let qq65 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq64
   let qq66 := Cash.Proof.pre σ 1 qq37
   let qq67 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq66
   have qq68 := Cash.Proof.mulR _ _ _ _ _ _ qq62 qq63 (@Cash.Proof.aj ℝ qq4 qq65 qq67)
   let qq69 := Cash.Proof.pre σ 1 (Cash.Proof.pre b 1 qq27)
   let qq70 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq69
   have qq71 := @Cash.Proof.aj ℝ qq4 qq65 (Cash.Proof.node qq70 qq67)
   have qq72 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq4 qq70 qq67) qq71
   have qq73 := Cash.Proof.normAdd _ _ _ _ _ qq59 (Cash.Proof.normMul _ _ _ _ _ qq61 qq15 qq68) qq72
   have qq74 := @Cash.Proof.cLeaf ℝ qq4 qq64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq75 := @Cash.Proof.cLeaf ℝ qq4 qq69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq76 := @Cash.Proof.cLeaf ℝ qq4 qq66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq77 := @Cash.Proof.both ℝ _ qq70 qq67 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq69) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq66) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq75 qq76 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq78 := Cash.Proof.both _ _ _ _ _ _ _ qq74 qq77 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq79 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq46 qq49 qq52) (Cash.Proof.normNeg _ _ _ qq73 qq78) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq81 := Cash.Proof.preR σ _ _ _ 1 (Cash.Proof.preR b _ _ _ 1 qq33)
   have qq82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq81 rfl
   let qq83 := Cash.Proof.pre qq2 1 qq37
   have qq84 := @Cash.Proof.preR ℝ _ σ (Cash.Proof.pre (Real.log 2) 1 Cash.Proof.eps) qq50 qq83 1 (Cash.Proof.preR qq2 _ _ _ 1 qq21)
   have qq85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq84 (@Eq.refl Bool true)
   have qq86 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre σ 1 (Cash.Proof.pre b 1 (Cash.Proof.pre (Real.log 2) 2 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre σ 1 qq83))
   have qq87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ σ _ _ _ 1 (@Cash.Proof.preR ℝ _ b _ qq27 _ 1 (Cash.Proof.preR qq2 _ _ _ 1 qq17))) rfl
   have qq88 := Cash.Proof.preB (Real.log 2) _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq4 qq20)
   have qq89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR σ _ _ _ 1 qq88) (@Eq.refl Bool true)
   have qq90 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre σ 1 (Cash.Proof.pre b 1 (Cash.Proof.pre qq2 1 (Cash.Proof.pre (Real.log 2) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre σ 1 (Cash.Proof.pre
     (Real.log 2) 2 qq20)))
   have qq91 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq82 qq85 qq86) (Cash.Proof.mulR _ _ _ _ _ _ qq87 qq89 qq90) (@Cash.Proof.ajs ℝ _ _ _)
   have qq93 := fun (qq1 : ¬-σ * PP.y q ≤ -(σ * b) * qq2 + -(σ * Real.log 2) * (Nat.cast (PNat.val q.2) - b)) => have qq80 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq79 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
     have qq92 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq44 (Cash.Proof.hmul _ _ _ _ _ qq11 qq80 qq91) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq92 :)
   exact Classical.byContradiction qq93)

lemma abs_of_bound (h : 1 < σ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ q, ‖c q‖ ≤ C) : Abs c σ :=
  abs_of_power_bound 1 (lt_trans zero_lt_one h) (by rwa [mul_one]) C hC
    (fun q _ ↦ ⟨by exact_mod_cast q.k_pos, hc q⟩)

lemma summable_pp (h : 1 < σ) :
    Summable (fun q : PP ↦ Real.exp (-σ * q.y)) := by
  simpa only [Abs, norm_one, one_mul] using
    abs_of_bound (c := fun _ ↦ 1) h 1 zero_le_one (by simp)

lemma finite_y_le (x : ℝ) : {q : PP | q.y ≤ x}.Finite := by
  have hf := (summable_pp (σ := 2) (by norm_num)).tendsto_cofinite_zero
  refine (mem_cofinite.mp (hf.eventually (gt_mem_nhds (Real.exp_pos (-2*x))))).subset ?_
  intro q (hq : q.y ≤ x)
  change ¬ Real.exp (-2 * q.y) < _
  rw [Real.exp_lt_exp]
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let qq4 := Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps
   have qq5 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (PP.y q)) qq5
   have qq7 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq4)
   have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 x) qq6 qq7
   have qq9 := @Cash.Proof.certify _ qq3 Cash.Proof.Kind.ge _ _ _ qq8 hq
   have qq10 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq10
   have qq12 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre x 1 Cash.Proof.eps)
   have qq13 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq12 rfl
   have qq14 := Cash.Proof.normMul _ _ _ _ _ qq11 (@Cash.Proof.normAtom ℝ qq3 x) qq13
   have qq15 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq4) rfl
   have qq16 := Cash.Proof.normMul _ _ _ _ _ qq11 (@Cash.Proof.normAtom ℝ qq3 (PP.y q)) qq15
   have qq17 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq18 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq4)
   have qq19 := Cash.Proof.normSub _ _ _ _ _ qq14 (Cash.Proof.normNeg _ _ _ qq16 qq17) qq18
   have qq21 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre x 1 Cash.Proof.eps)
   have qq22 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) qq21 rfl
   have qq23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq4) rfl
   have qq24 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4)
   have qq26 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq27 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq28 := Cash.Proof.both _ _ _ _ _ _ _ qq26 qq27 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
   have qq30 := fun (qq1 : ¬¬-2 * PP.y q < -2 * x) => have qq20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq19 (@Classical.byContradiction _ qq1) :); have qq25 := (Cash.Proof.hmul _ _ _ _ _ qq20 (@Cash.Proof.hpos ℝ qq3
     (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq22 qq23 qq24) :); have qq29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq9 qq25 qq28 :); (Cash.Proof.hfalse qq29 :)
   exact Classical.byContradiction qq30)

def through (x : ℝ) : Finset PP := (finite_y_le x).toFinset

@[simp] lemma mem_through {x : ℝ} {q : PP} : q ∈ through x ↔ q.y ≤ x :=
  Set.Finite.mem_toFinset _

lemma Abs.mono (h : Abs c σ) (hle : σ ≤ τ) : Abs c τ :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun q ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                 have qq3 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre σ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 σ) qq3
                                                                 have qq5 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre τ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre σ 1 Cash.Proof.eps))
                                                                 have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 τ) qq4 qq5
                                                                 have qq7 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.ge _ _ _ qq6 hle
                                                                 have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                                 have qq9 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps))
                                                                 have qq10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (PP.y q)) qq8 qq9
                                                                 have qq11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq10 (PP.y_pos q)
                                                                 have qq12 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre τ 1 Cash.Proof.eps)
                                                                 have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (PP.y q) _ _ _ 1 qq12) rfl
                                                                 have qq14 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)
                                                                 have qq15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL σ _ _ _ 1 qq14) rfl
                                                                 have qq16 := Cash.Proof.mulL _ _ _ _ _ _ qq13 qq15 (@Cash.Proof.aj ℝ _ _ _)
                                                                 have qq17 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre τ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 τ) qq17
                                                                 have qq19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (PP.y q) _ _ _ 1 qq12) rfl
                                                                 have qq20 := Cash.Proof.normMul _ _ _ _ _ qq18 (@Cash.Proof.normAtom ℝ qq2 (PP.y q)) qq19
                                                                 have qq21 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre σ 1 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ qq4 (@Cash.Proof.normAtom ℝ qq2 (PP.y q)) qq15) qq21
                                                                 have qq23 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (PP.y q) 1 (Cash.Proof.pre τ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre σ 1
                                                                   (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)))
                                                                 have qq26 := fun (qq1 : ¬-τ * PP.y q ≤ -σ * PP.y q) => have qq24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq20 qq22 qq23)
                                                                   (Cash.Proof.negLE _ _ _ qq1) :); have qq25 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq7 qq11 qq16) qq24 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                   (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) qq21 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) :); (Cash.Proof.hfalse qq25 :)
                                                                 exact Classical.byContradiction qq26))) (norm_nonneg _))
    h

def diff (c : PP → ℂ) (q : PP) : ℂ := c q * q.y

lemma Abs.diff (h : Abs c σ) (hlt : σ < τ) : Abs (diff c) τ := by
  refine (Summable.mul_left (τ-σ)⁻¹ h).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun q ↦ ?_)
  rw [DirSeries.diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg q.y_pos.le]
  have he := Real.exp_add ((τ-σ) * q.y) (-τ * q.y)
  rw [show (τ-σ)*q.y + -τ*q.y = -σ*q.y by (set_option backward.isDefEq.respectTransparency false in
                                           let qq2 := (τ - σ) * PP.y q + -τ * PP.y q
                                           let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           have qq5 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre σ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 σ) qq5
                                           have qq7 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)
                                           have qq8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL σ _ _ _ 1 qq7) rfl
                                           have qq9 := Cash.Proof.normMul _ _ _ _ _ qq6 (@Cash.Proof.normAtom ℝ qq4 (PP.y q)) qq8
                                           have qq10 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre τ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre σ 1 Cash.Proof.eps))
                                           have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 τ) qq6 qq10
                                           have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL τ _ _ _ 1 qq7) rfl
                                           have qq13 := Cash.Proof.mulL _ _ _ _ _ _ qq8 qq12 (@Cash.Proof.aj ℝ _ _ _)
                                           have qq14 := Cash.Proof.normMul _ _ _ _ _ qq11 (@Cash.Proof.normAtom ℝ qq4 (PP.y q)) qq13
                                           have qq15 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre τ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 τ) qq15
                                           have qq17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL τ _ _ _ 1 qq7) rfl
                                           have qq18 := Cash.Proof.normMul _ _ _ _ _ qq16 (@Cash.Proof.normAtom ℝ qq4 (PP.y q)) qq17
                                           have qq19 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre τ 1 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq20 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre σ 1 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)))
                                           have qq21 := Cash.Proof.normAdd _ _ _ _ _ qq14 qq18 (Cash.Proof.left1 _ _ _ _ _ qq19 qq20)
                                           have qq22 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre σ 1 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have qq23 := Cash.Proof.normSub _ _ _ _ _ qq9 (Cash.Proof.normNeg _ _ _ qq21 qq22) qq22
                                           have qq24 := fun (qq3 : Cash.Proof.cmp Cash.Proof.Kind.gt qq2 (-σ * PP.y q)) => Cash.Proof.certify _ _ _ _ qq23 qq3
                                           have qq27 := fun (qq25 : Cash.Proof.cmp Cash.Proof.Kind.gt (-σ * PP.y q) qq2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ _ _ _ qq21
                                             (@Cash.Proof.normNeg ℝ _ _ _ _ qq9 qq22) qq22) qq25
                                           have qq29 := @Cash.Proof.mzl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                           have qq30 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ qq4) qq29
                                           have qq32 := fun (qq28 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have qq31 := (Cash.Proof.hadd _ _ _ _ _ qq28 qq30 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z) :);
                                             (Cash.Proof.hfalse qq31 :)
                                           have qq35 := fun (qq1 : ¬qq2 = -σ * PP.y q) => have qq33 := (Or.resolve_left (Or.imp qq24 qq27 (Cash.Proof.neCases _ _ _ qq1)) qq32 :); have qq34 := (Cash.Proof.hadd _ _ _ _ _ qq33
                                             (@Cash.Proof.hz ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z) :); (Cash.Proof.hfalse qq34 :)
                                           exact Classical.byContradiction qq35)] at he
  rw [he]
  rw [le_inv_mul_iff₀ (sub_pos.mpr hlt)]
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := ‖c q‖
   let qq3 := Real.exp (-τ * PP.y q)
   let qq4 := (τ - σ) * PP.y q
   let qq5 := Real.exp qq4
   have qq6 := @norm_nonneg ℂ SeminormedAddCommGroup.toSeminormedAddGroup (c q)
   let qq7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have qq8 := @Cash.Proof.certify _ qq7 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.azr ℝ _ _)) qq6
   have qq9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (Real.exp_pos (-τ * PP.y q))
   let qq10 := Cash.Proof.pre qq3 1 Cash.Proof.eps
   have qq11 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq10)
   have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq11 (@Eq.refl Bool true)
   let qq13 := Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps
   have qq14 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq13)
   have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq14 rfl
   have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) (@Cash.Proof.normAtom ℝ qq7 (PP.y q)) qq15
   have qq17 := Cash.Proof.preR qq3 _ _ _ 1 (@Cash.Proof.epsR ℝ qq7 qq13)
   have qq18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq17) (@Eq.refl Bool true)
   have qq19 := Cash.Proof.normMul _ _ _ _ _ qq16 (@Cash.Proof.normAtom ℝ qq7 qq3) qq18
   have qq20 := Cash.Proof.preL τ _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq13)
   have qq21 := Cash.Proof.preR qq2 _ _ _ 1 (Cash.Proof.preR qq3 _ _ _ 1 qq20)
   have qq22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq21 (@Eq.refl Bool true)
   have qq23 := Cash.Proof.preL σ _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq13)
   have qq24 := Cash.Proof.preR qq2 _ _ _ 1 (Cash.Proof.preR qq3 _ _ _ 1 qq23)
   have qq25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq24 (@Eq.refl Bool true)
   have qq26 := Cash.Proof.mulL _ _ _ _ _ _ qq22 qq25 (@Cash.Proof.ajs ℝ _ _ _)
   have qq27 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre σ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 σ) qq27
   have qq29 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre τ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre σ 1 Cash.Proof.eps))
   have qq30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 τ) qq28 qq29
   have qq31 := Cash.Proof.preL qq5 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq10)
   have qq32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq31 (@Eq.refl Bool true)
   have qq33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) (@Cash.Proof.normAtom ℝ qq7 qq3) qq32
   let qq34 := Cash.Proof.pre qq5 1 qq10
   have qq35 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq34)
   have qq36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq35 (@Eq.refl Bool true)
   have qq37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq33 qq36
   let qq38 := Cash.Proof.pre qq2 1 qq34
   have qq39 := @Cash.Proof.cLeaf ℝ qq7 qq38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq40 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq30 qq19 qq26) (Cash.Proof.normNeg _ _ _ qq37 qq39) (@Cash.Proof.aj ℝ _ _ _)
   have qq42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq20 rfl
   have qq43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq23 rfl
   have qq44 := Cash.Proof.mulL _ _ _ _ _ _ qq42 qq43 (@Cash.Proof.aj ℝ _ _ _)
   have qq45 := Cash.Proof.normMul _ _ _ _ _ qq30 (@Cash.Proof.normAtom ℝ qq7 (PP.y q)) qq44
   let qq46 := Cash.Proof.pre τ 1 qq13
   let qq47 := Cash.Proof.pre σ 1 qq13
   have qq48 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq46) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq47)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have qq49 := Cash.Proof.normAdd _ _ _ _ _ qq45 (@Cash.Proof.normOne ℝ qq7) qq48
   have qq50 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq51 := @Cash.Proof.cLeaf ℝ qq7 qq46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq52 := @Cash.Proof.cLeaf ℝ qq7 qq47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq53 := Cash.Proof.both _ _ _ _ _ _ _ qq51 qq52 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq54 := Cash.Proof.both _ _ _ _ _ _ _ qq50 qq53 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) (Cash.Proof.normNeg _ _ _ qq49 qq54) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq55 (Real.add_one_le_exp qq4)
   have qq57 := @Cash.Proof.preR ℝ _ qq5 qq10 Cash.Proof.eps qq10 1 (@Cash.Proof.epsR ℝ qq7 qq10)
   have qq58 := @Cash.Proof.preL ℝ _ qq2 qq10 (Cash.Proof.pre qq5 1 Cash.Proof.eps) qq34 1 qq57
   have qq59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq58 (@Eq.refl Bool true)
   let qq60 := Cash.Proof.pre qq2 1 qq10
   have qq61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq60) (@Eq.refl Bool true)
   have qq62 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq60) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq38)
   have qq63 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq46)
   have qq64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq63) (@Eq.refl Bool true)
   have qq65 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq47)
   have qq66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq65) (@Eq.refl Bool true)
   have qq67 := Cash.Proof.mulR _ _ _ _ _ _ qq64 qq66 (@Cash.Proof.ajs ℝ _ _ _)
   have qq68 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq61 qq59 qq62) qq67 (@Cash.Proof.ajs ℝ _ _ _)
   have qq69 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq8 qq9 qq12) qq56 qq68
   have qq71 := @Cash.Proof.cLeaf ℝ qq7 qq60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq73 := fun (qq1 : ¬(τ - σ) * (qq2 * PP.y q * qq3) ≤ qq2 * (qq5 * qq3)) => have qq41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq40 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
     have qq70 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq41 qq69 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq38 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
     have qq72 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq8 qq9 qq12) qq70 qq71 :); (Cash.Proof.hfalse qq72 :)
   exact Classical.byContradiction qq73)

def term (c : PP → ℂ) (s : ℂ) (q : PP) := c q * Complex.exp (-s * q.y)

def total (c : PP → ℂ) (s : ℂ) := ∑' q, term c s q

variable {s : ℂ}

lemma norm_term (q : PP) : ‖term c s q‖ = ‖c q‖ * Real.exp (-s.re * q.y) := by
  simp [term, Complex.norm_exp]

lemma Abs.sum (h : Abs c s.re) : Summable (term c s) :=
  .of_norm (by simp_rw [norm_term]; exact h)

lemma Abs.hasSum (h : Abs c s.re) : HasSum (term c s) (total c s) :=
  h.sum.hasSum

lemma half_open (x : ℝ) : IsOpen {s : ℂ | x < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

lemma half_conn (x : ℝ) : IsPreconnected {s : ℂ | x < s.re} :=
  (convex_halfSpace_gt Complex.reLm.isLinear x).isPreconnected

lemma Abs.hasDerivAt (h : Abs c σ) (hs : σ < s.re) :
    HasDerivAt (total c) (-total (DirSeries.diff c) s) s := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [total, ← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun q s ↦ term c s q)
    (g' := fun q s ↦ -term (DirSeries.diff c) s q)
    (h.diff hτ) (half_open τ) (half_conn τ) ?_ ?_ hτ' (h.mono hs.le).sum hτ'
  · intro q z _
    unfold term DirSeries.diff
    refine (((hasDerivAt_id' z).neg.mul_const (q.y : ℂ)).cexp.const_mul (c q)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  · intro q z (hz : τ < z.re)
    rw [norm_neg, norm_term]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                              let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                              have qq3 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre τ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 τ) qq3
                                                              have qq5 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z.re 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre τ 1 Cash.Proof.eps))
                                                              have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 z.re) qq4 qq5
                                                              have qq7 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.gt _ _ _ qq6 hz
                                                              have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                              have qq9 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps))
                                                              have qq10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (PP.y q)) qq8 qq9
                                                              have qq11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq10 (PP.y_pos q)
                                                              have qq12 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre z.re 1 Cash.Proof.eps)
                                                              have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (PP.y q) _ _ _ 1 qq12) rfl
                                                              have qq14 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)
                                                              have qq15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL τ _ _ _ 1 qq14) rfl
                                                              have qq16 := Cash.Proof.mulL _ _ _ _ _ _ qq13 qq15 (@Cash.Proof.aj ℝ _ _ _)
                                                              have qq17 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre z.re 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 z.re) qq17
                                                              have qq19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (PP.y q) _ _ _ 1 qq12) rfl
                                                              have qq20 := Cash.Proof.normMul _ _ _ _ _ qq18 (@Cash.Proof.normAtom ℝ qq2 (PP.y q)) qq19
                                                              have qq21 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre τ 1 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have qq22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ qq4 (@Cash.Proof.normAtom ℝ qq2 (PP.y q)) qq15) qq21
                                                              have qq23 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (PP.y q) 1 (Cash.Proof.pre z.re 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre τ 1
                                                                (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)))
                                                              have qq26 := fun (qq1 : ¬-z.re * PP.y q ≤ -τ * PP.y q) => have qq24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq20 qq22 qq23)
                                                                (Cash.Proof.negLE _ _ _ qq1) :); have qq25 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq7 qq11 qq16) qq24 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) qq21 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) :); (Cash.Proof.hfalse qq25 :)
                                                              exact Classical.byContradiction qq26))) (norm_nonneg _)

end OAI.NumberTheory.RankCircuits.DirSeries
