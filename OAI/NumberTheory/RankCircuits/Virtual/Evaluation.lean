-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Virtual.Tap
public import OAI.NumberTheory.RankCircuits.Virtual.Yard

/-!
# Evaluation algebras in a world
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable (W)

def yard (x : ℝ) : Yard L (Sig S L α) where
  High z a := W.Tap z (rod (S.core x) a)
  scalar r _ h := W.tap_scalar r (Eventually.of_forall fun _ => h)
  weaken h g := h.lower g
  sub h g := h.sub g
  mul h g := h.mul_rod g
  root n hn h g := h.root n hn g

/-- Evaluable at x (finite height tap). -/
def Eval (x : ℝ) (z : Sig S L α) : Prop :=
  ∃ a, W.Tap z (rod (S.core x) a)

def A (x : ℝ) : Type := SeparationQuotient (W.yard x).Part

instance (x) : NormedCommRing (W.A x) := by unfold A; infer_instance

instance (x) : NormedAlgebra L (W.A x) :=
  SeparationQuotient.instNormedAlgebra (E := (W.yard x).Part) L

open SeparationQuotient

def point (x) : (W.yard x).Part →ₐ[L] W.A x where
  toFun := SeparationQuotient.mk
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' _ := rfl

lemma point_on (x) : Function.Surjective (W.point x) := surjective_mk

lemma norm_point (x q) : ‖W.point x q‖ = ‖q‖ := norm_mk q

lemma norm_unit (x) : ‖(1 : W.A x)‖ ≤ 1 := by
  rw [← map_one (W.point x), W.norm_point]
  exact (W.yard x).unit

lemma ultra (x) (a b : W.A x) : ‖a+b‖ ≤ max ‖a‖ ‖b‖ := by
  obtain ⟨a,rfl⟩ := W.point_on _ a
  obtain ⟨b,rfl⟩ := W.point_on _ b
  rw [← map_add,norm_point,norm_point,norm_point]
  exact (W.yard x).ultra a b

lemma power (x) (a : W.A x) (n : ℕ) (hn : 0 < n) : ‖a^n‖ = ‖a‖^n := by
  obtain ⟨a,rfl⟩ := W.point_on _ a
  rw [← map_pow,norm_point,norm_point]
  exact (W.yard x).power a n hn

instance (x) : IsUltrametricDist (W.A x) := ⟨by
  intro a b c
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  simpa using W.ultra x (a-b) (b-c)⟩

/-- Value, meaningful for evaluable signals. -/
def val (x) (z : Sig S L α) : W.A x :=
  if h : W.Eval x z then W.point x ⟨z,h⟩ else 0

variable {W} {x a : ℝ}

lemma Eval.val (h : W.Eval x z) : W.val x z = W.point x ⟨z,h⟩ := dif_pos h

lemma Tap.eval (h : W.Tap z (rod (S.core x) a)) : W.Eval x z := ⟨a,h⟩

lemma Tap.norm_le (h : W.Tap z (rod (S.core x) a)) : ‖W.val x z‖ ≤ exp (-a) := by
  erw [h.eval.val,norm_point]; exact (W.yard x).norm_le h

lemma Eval.tap (h : W.Eval x z) (g : ‖W.val x z‖ < exp (-a)) :
    W.Tap z (rod (S.core x) a) := by
  rw [h.val,norm_point] at g
  exact (W.yard x).of_lt g

variable (W)

lemma exists_eval (x) (a : W.A x) : ∃ z, W.Eval x z ∧ W.val x z = a := by
  obtain ⟨⟨z,hz⟩,rfl⟩ := W.point_on _ a
  exact ⟨z,hz,dif_pos hz⟩

lemma eval_zero (x) : W.Eval x 0 := ⟨0,W.tap_zero _⟩

lemma val_zero (x) : W.val x 0 = 0 := by
  rw [(W.eval_zero x).val]; exact map_zero (W.point x)

lemma eval_scalar (x) (r : L) : W.Eval x (algebraMap L _ r) :=
  (W.yard x).bounded.algebraMap_mem _

lemma val_scalar (x) (r : L) : W.val x (algebraMap L _ r) = algebraMap L _ r := by
  rw [(W.eval_scalar x r).val]; exact (W.point x).commutes r

lemma eval_one (x) : W.Eval x 1 := by simpa using W.eval_scalar x 1

lemma val_one (x) : W.val x 1 = 1 := by simpa using W.val_scalar x 1

variable {W}

lemma Eval.add (hz : W.Eval x z) (hw : W.Eval x w) : W.Eval x (z + w) :=
  (W.yard x).bounded.add_mem hz hw

lemma Eval.val_add (hz : W.Eval x z) (hw : W.Eval x w) :
    W.val x (z + w) = W.val x z + W.val x w := by
  rw [(hz.add hw).val, hz.val, hw.val, ← map_add]; rfl

lemma Eval.sub (hz : W.Eval x z) (hw : W.Eval x w) : W.Eval x (z - w) :=
  (W.yard x).bounded.sub_mem hz hw

lemma Eval.val_sub (hz : W.Eval x z) (hw : W.Eval x w) :
    W.val x (z - w) = W.val x z - W.val x w := by
  rw [(hz.sub hw).val, hz.val, hw.val, ← map_sub]; rfl

lemma Eval.mul (hz : W.Eval x z) (hw : W.Eval x w) : W.Eval x (z * w) :=
  (W.yard x).bounded.mul_mem hz hw

lemma Eval.val_mul (hz : W.Eval x z) (hw : W.Eval x w) :
    W.val x (z * w) = W.val x z * W.val x w := by
  rw [(hz.mul hw).val, hz.val, hw.val, ← map_mul]; rfl

lemma Eval.neg (hz : W.Eval x z) : W.Eval x (-z) :=
  (W.yard x).bounded.neg_mem hz

lemma Eval.val_neg (hz : W.Eval x z) : W.val x (-z) = -W.val x z := by
  rw [hz.neg.val, hz.val, ← map_neg]; rfl

lemma Eval.smul (hz : W.Eval x z) (r : L) : W.Eval x (r • z) :=
  (W.yard x).bounded.smul_mem hz r

lemma Eval.val_smul (hz : W.Eval x z) (r : L) : W.val x (r • z) = r • W.val x z := by
  rw [(hz.smul r).val,hz.val,← map_smul]; rfl

lemma Eval.zero_iff (hz : W.Eval x z) :
    W.val x z = 0 ↔ ∀ h, W.Tap z (rod (S.core x) h) :=
  ⟨fun he _ => hz.tap (by rw [he,norm_zero]; positivity), fun g =>
    norm_le_zero_iff.mp (exp_test le_rfl fun a _ => (g a).norm_le)⟩

/-- Evaluability along a segment between evaluable endpoints. -/
lemma Eval.bridge {y t : ℝ} (hx : W.Eval x z) (hy : W.Eval y z) (ht : t ∈ Ioo x y) :
    W.Eval t z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let r := (t-x)/(y-x)
  rcases ht with ⟨h1,h2⟩
  exact ⟨(1-r)*a+r*b-1, ha.bridge (p := fun _ => y) (b := fun _ => b) hb
    (Eventually.of_forall fun _ => ⟨r,⟨by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           let q3 := y - x
                                           let q4 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
                                           have q5 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q4)
                                           have q6 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q5 rfl
                                           have q7 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q4)
                                           have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                           have q9 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 q4)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q4))
                                           have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ t x _ _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x)
                                             (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 (q3⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q6 q8 q9)
                                           have q11 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (t - x) q3) q10
                                           have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 q4) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 q4) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                           have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q11 q14) (@Cash.Proof.azl ℝ _ _)
                                           have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q17
                                           have q19 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                           have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q18 q19
                                           have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 h1
                                           have q24 := fun (q22 : 0 < q3⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (q3⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                             (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q22
                                           have q26 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                           have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ y x _ _ _ (@Cash.Proof.normAtom ℝ _ y) q18 (@Cash.Proof.aj ℝ _ _ _)) q28
                                           let q30 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                           have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q29 (@Cash.Proof.azl ℝ q2 q30)
                                           have q33 := fun (q25 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 q25
                                           have q34 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q3))
                                           have q36 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q36
                                           have q38 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                           have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q37 q38
                                           have q40 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 h2
                                           have q41 := Cash.Proof.hadd _ _ _ _ _ q40 q21 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                           have q42 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q43 := Cash.Proof.both _ _ _ _ _ _ _ q42 q17 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                           have q45 := fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.ge q30) => have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q41 q43 :); (Cash.Proof.hfalse q44 :)
                                           have q46 := Or.resolve_right (Or.imp q24 q33 (And.left q34)) q45
                                           have q47 := Cash.Proof.hmul _ _ _ _ _ q21 q46 (Cash.Proof.mulL _ _ _ _ _ _ q6 q8 q9)
                                           have q49 := fun (q1 : ¬0 < r) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (Cash.Proof.negLT _ _ _ q1) :); have q48 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q47
                                             (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q48 :)
                                           exact Classical.byContradiction q49),by (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                    have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q3
                                                                                    have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                      (Cash.Proof.pre t 1 Cash.Proof.eps))
                                                                                    have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q4 q5
                                                                                    have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 h2
                                                                                    let q9 := y - x
                                                                                    have q11 := fun (q8 : 0 < q9⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                                      (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q8
                                                                                    have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                    have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ y x _ _ _ (@Cash.Proof.normAtom ℝ q2 y) (@Cash.Proof.normNeg ℝ _ x _ _
                                                                                      (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) q15
                                                                                    have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q16 (@Cash.Proof.azl ℝ _ _)
                                                                                    have q19 := fun (q12 : q9 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 q12
                                                                                    have q20 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q9))
                                                                                    let q22 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                                                                    have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q23
                                                                                    have q25 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                      (Cash.Proof.pre x 1 Cash.Proof.eps))
                                                                                    have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q24 q25
                                                                                    have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 h1
                                                                                    have q28 := Cash.Proof.hadd _ _ _ _ _ q27 q7 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) q3 (@Cash.Proof.azr ℝ _ _))
                                                                                    have q29 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q30 := Cash.Proof.both _ _ _ _ _ _ _ q29 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                    have q32 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.ge q22) => have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q28 q30 :);
                                                                                      (Cash.Proof.hfalse q31 :)
                                                                                    have q33 := Or.resolve_right (Or.imp q11 q19 (And.left q20)) q32
                                                                                    let q34 := Cash.Proof.pre q9⁻¹ 1 Cash.Proof.eps
                                                                                    have q35 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q34)
                                                                                    have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                                                                    have q37 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q34)
                                                                                    have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q37 rfl
                                                                                    have q39 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 q34)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q34))
                                                                                    have q40 := Cash.Proof.hmul _ _ _ _ _ q7 q33 (Cash.Proof.mulL _ _ _ _ _ _ q36 q38 q39)
                                                                                    have q41 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q34)
                                                                                    have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
                                                                                    have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                                                                    have q44 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 q34)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q34))
                                                                                    have q45 := Cash.Proof.normMul _ _ _ _ _ q26 (@Cash.Proof.normAtom ℝ q2 (q9⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q42 q43 q44)
                                                                                    have q46 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (t - x) q9) q45
                                                                                    have q47 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q47
                                                                                    have q49 := Cash.Proof.normSub _ _ _ _ _ q46 q48 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                    have q53 := fun (q51 : q9 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q51
                                                                                    have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ y x _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q24 (@Cash.Proof.aj ℝ _ _ _))
                                                                                      (@Cash.Proof.normAtom ℝ q2 (q9⁻¹)) (@Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q36 q42 (@Cash.Proof.ajs ℝ _ _ _))
                                                                                    have q56 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 q34) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q57 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 q34) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q58 := Cash.Proof.both _ _ _ _ _ _ _ q56 q57 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                    have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q55 q58) (@Cash.Proof.aj ℝ _ _ _)
                                                                                    have q61 := fun (q54 : q9 * q9⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q59 q54
                                                                                    have q64 := fun (q62 : Cash.Proof.Holds Cash.Proof.Kind.eq q22) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q22 _ _ q62 q28 q30)
                                                                                    have q65 := Or.resolve_left (Or.imp q53 q61 (And.right (And.right q20))) q64
                                                                                    have q68 := fun (q1 : ¬r < 1) => have q50 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 (Cash.Proof.negLT _ _ _ q1) :);
                                                                                      have q66 := (Cash.Proof.hadd _ _ _ _ _ q50 q65 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                                      (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q56 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                                      have q67 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q40 q66 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q57
                                                                                      (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q67 :)
                                                                                    exact Classical.byContradiction q68)⟩,by 
                                                           (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 := (1 - r) * x + r * y
                                                            let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                            let q5 := y - x
                                                            let q6 := Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps
                                                            have q7 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
                                                            have q8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q7 rfl
                                                            have q9 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
                                                            have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                                            let q11 := Cash.Proof.pre x 1 q6
                                                            let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                            have q13 := @Cash.Proof.ajs ℝ q4 q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q6))
                                                            have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ t x _ _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x)
                                                              (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q4 (q5⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q8 q10 q13)
                                                            have q15 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (t - x) q5) q14
                                                            have q16 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q17 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre t 1 q6) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q18 := Cash.Proof.both _ _ _ _ _ _ _ q17 q16 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q15 q18) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                              (@Cash.Proof.aj ℝ _ _ _))
                                                            let q20 := Cash.Proof.pre x 1 Cash.Proof.eps
                                                            have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q20) rfl
                                                            have q22 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
                                                            have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q22) rfl
                                                            have q24 := Cash.Proof.mulL _ _ _ _ _ _ q21 q23 (@Cash.Proof.ajs ℝ _ _ _)
                                                            have q25 := Cash.Proof.preB x _ _ _ 1 1 (@Cash.Proof.epsR ℝ q4 q6)
                                                            have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                                            let q27 := Cash.Proof.pre t 1 q11
                                                            let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
                                                            let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                                                            let q30 := Cash.Proof.pre x 2 q6
                                                            let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                                                            have q32 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q28 q29) q31
                                                            have q33 := Cash.Proof.normMul _ _ _ _ _ q19 (@Cash.Proof.normAtom ℝ q4 x) (Cash.Proof.mulL _ _ _ _ _ _ q24 q26 q32)
                                                            have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ t q6 _ _ 1 (@Cash.Proof.preR ℝ _ y q6 _ q6 1 (@Cash.Proof.epsR ℝ q4 q6))) rfl
                                                            have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ x q6 _ _ 1 (@Cash.Proof.preR ℝ _ y q6 _ q6 1 (@Cash.Proof.epsR ℝ q4 q6))) rfl
                                                            let q36 := Cash.Proof.pre y 1 q6
                                                            let q37 := Cash.Proof.pre t 1 q36
                                                            let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                                                            let q39 := Cash.Proof.pre x 1 q36
                                                            let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                                                            have q41 := Cash.Proof.mulL _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj ℝ q4 q38 q40)
                                                            have q42 := Cash.Proof.normMul _ _ _ _ _ q15 (@Cash.Proof.normAtom ℝ q4 y) q41
                                                            have q43 := Cash.Proof.normAdd _ _ _ _ _ q33 q42 (@Cash.Proof.both ℝ _ _ q31 q38 q40 _ _ _ (@Cash.Proof.left1 ℝ _ q28 q29 q38 _ _ (@Cash.Proof.ajs ℝ _ q29 q38)
                                                              (@Cash.Proof.aj ℝ _ q28 _)) (@Cash.Proof.ajs ℝ _ q31 q40) (@Cash.Proof.aj ℝ _ _ _))
                                                            let q44 := Cash.Proof.pre t 1 Cash.Proof.eps
                                                            have q45 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q45
                                                            have q47 := Cash.Proof.normSub _ _ _ _ _ q43 q46 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q40 q31 _ _ _ (@Cash.Proof.aj ℝ _ q31 _) (@Cash.Proof.aj ℝ _ q40 _))
                                                              (@Cash.Proof.aj ℝ _ _ _))
                                                            have q48 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt t q2) => Cash.Proof.certify _ _ _ _ q47 q3
                                                            have q50 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q51 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q52 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
                                                            let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                                                            have q55 := @Cash.Proof.both ℝ _ q38 q29 q53 q54 Cash.Proof.z Cash.Proof.z Cash.Proof.z q51 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q56 := Cash.Proof.both _ _ _ _ _ _ _ q50 q55 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q57 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q58 := @Cash.Proof.cLeaf ℝ q4 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                                                            let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                                                            have q61 := @Cash.Proof.both ℝ _ q40 q31 q59 q60 Cash.Proof.z Cash.Proof.z Cash.Proof.z q57 q58 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q62 := Cash.Proof.both _ _ _ _ _ _ _ q56 q61 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) (Cash.Proof.normNeg _ _ _ q43 q62) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q59 q60 _ _ _
                                                              (@Cash.Proof.ajs ℝ _ _ q60) (@Cash.Proof.aj ℝ _ q59 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                            have q64 := fun (q49 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 t) => Cash.Proof.certify _ _ _ _ q63 q49
                                                            let q66 := Cash.Proof.node q38 q29
                                                            let q67 := Cash.Proof.node q28 q66
                                                            let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                                                            let q69 := Cash.Proof.node q31 q68
                                                            let q70 := Cash.Proof.node q40 q69
                                                            let q71 := Cash.Proof.node q67 q70
                                                            have q73 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q74 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q75 := Cash.Proof.both _ _ _ _ _ _ _ q73 q74 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ y x _ q54 _ (@Cash.Proof.normAtom ℝ q4 y) (@Cash.Proof.normNeg ℝ _ x q29 q54 (@Cash.Proof.normAtom ℝ q4 x) q52)
                                                              (@Cash.Proof.aj ℝ _ _ q54)) q75
                                                            let q77 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) q29
                                                            have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q76 (@Cash.Proof.azl ℝ q4 q77)
                                                            have q80 := fun (q72 : q5 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q78 q72
                                                            have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q52
                                                            have q83 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) q54
                                                            have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 y) q82 q83
                                                            have q85 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
                                                            have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
                                                            let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                                                            have q88 := Cash.Proof.mulL _ _ _ _ _ _ q86 q8 (@Cash.Proof.ajs ℝ q4 q87 q12)
                                                            have q89 := Cash.Proof.normMul _ _ _ _ _ q84 (@Cash.Proof.normAtom ℝ q4 (q5⁻¹)) q88
                                                            have q90 := @Cash.Proof.cLeaf ℝ q4 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                            let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
                                                            have q93 := @Cash.Proof.both ℝ _ q12 q87 q91 q92 Cash.Proof.z Cash.Proof.z Cash.Proof.z q16 q90 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q89 q93) (@Cash.Proof.aj ℝ _ _ _)
                                                            have q96 := fun (q81 : q5 * q5⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q94 q81
                                                            have q97 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q5))
                                                            have q99 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ y t _ q68 _ (@Cash.Proof.normAtom ℝ q4 y) q46 (@Cash.Proof.aj ℝ _ _ q68)) h2
                                                            have q100 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ t x _ q54 _ (@Cash.Proof.normAtom ℝ q4 t) q82 (@Cash.Proof.ajs ℝ _ _ q54)) h1
                                                            have q101 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q102 := Cash.Proof.both _ _ _ _ _ _ _ q83 q101 (@Cash.Proof.azr ℝ _ _)
                                                            have q103 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q104 := Cash.Proof.both _ _ _ _ _ _ _ q103 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q106 := fun (q98 : Cash.Proof.Holds Cash.Proof.Kind.eq q77) => have q105 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q98 (Cash.Proof.hadd _ _ _ _ _ q99 q100 q102) q104 :);
                                                              (Cash.Proof.hfalse q105 :)
                                                            have q107 := Or.resolve_left (Or.imp q80 q96 (And.right (And.right q97))) q106
                                                            have q108 := @Cash.Proof.preR ℝ _ x q36 Cash.Proof.eps q36 1 (@Cash.Proof.epsR ℝ q4 q36)
                                                            have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q108 (@Eq.refl Bool true)
                                                            let q110 := Cash.Proof.node q40 q31
                                                            have q111 := @Cash.Proof.mulL ℝ _ q91 q92 q29 q31 q40 q110 q26 q109 (@Cash.Proof.ajs ℝ q4 q31 q40)
                                                            have q112 := @Cash.Proof.preR ℝ _ t q11 Cash.Proof.eps q11 1 (@Cash.Proof.epsR ℝ q4 q11)
                                                            have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q112 (@Eq.refl Bool true)
                                                            have q114 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q36)
                                                            have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q114 rfl
                                                            let q116 := Cash.Proof.node q28 q38
                                                            have q117 := @Cash.Proof.mulL ℝ _ q91 q92 q68 q28 q38 q116 q113 q115 (@Cash.Proof.aj ℝ q4 q28 q38)
                                                            have q118 := Cash.Proof.mulR _ _ _ _ _ _ q111 q117 (@Cash.Proof.ajs ℝ q4 q110 q116)
                                                            have q119 := @Cash.Proof.right1 ℝ _ q28 q38 q29 q66 q67 (@Cash.Proof.ajs ℝ q4 q29 q38) (@Cash.Proof.aj ℝ q4 q28 q66)
                                                            have q120 := @Cash.Proof.right1 ℝ _ q40 q31 q68 q69 q70 (@Cash.Proof.ajs ℝ q4 q68 q31) (@Cash.Proof.aj ℝ q4 q40 q69)
                                                            have q121 := @Cash.Proof.both ℝ _ q29 q68 q116 q110 q67 q70 q71 q119 q120 (@Cash.Proof.aj ℝ q4 q67 q70)
                                                            have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q44) rfl
                                                            have q123 := Cash.Proof.mulR _ _ _ _ _ _ q21 q122 (@Cash.Proof.aj ℝ q4 q29 q68)
                                                            have q124 := Cash.Proof.heqMul _ _ _ q107 (Cash.Proof.mulL _ _ _ _ _ _ q123 q118 q121)
                                                            have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) (@Eq.refl Bool true)
                                                            have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q37) (@Eq.refl Bool true)
                                                            have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q20) rfl
                                                            let q128 := Cash.Proof.node q53 q54
                                                            have q129 := @Cash.Proof.mulL ℝ _ q38 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q53 q54 q128 q126 q127 (@Cash.Proof.aj ℝ q4 q53 q54)
                                                            let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                                            have q131 := Cash.Proof.mulL _ _ _ _ _ _ q125 q129 (@Cash.Proof.aj ℝ q4 q130 q128)
                                                            have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q39) (@Eq.refl Bool true)
                                                            have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q30) (@Eq.refl Bool true)
                                                            have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q44) rfl
                                                            let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                                            let q136 := Cash.Proof.node q60 q135
                                                            have q137 := @Cash.Proof.mulL ℝ _ q31 q68 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q60 q135 q136 q133 q134 (@Cash.Proof.aj ℝ q4 q60 q135)
                                                            have q138 := Cash.Proof.mulL _ _ _ _ _ _ q132 q137 (@Cash.Proof.aj ℝ q4 q59 q136)
                                                            have q139 := Cash.Proof.mulL _ _ _ _ _ _ q131 q138 (@Cash.Proof.aj ℝ _ _ _)
                                                            have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
                                                            have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q37) rfl
                                                            have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q20) rfl
                                                            have q143 := @Cash.Proof.mulL ℝ _ q53 q54 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q38 q29 q66 q141 q142 (@Cash.Proof.aj ℝ q4 q38 q29)
                                                            have q144 := @Cash.Proof.mulL ℝ _ q130 q128 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q28 q66 q67 q140 q143 (@Cash.Proof.aj ℝ q4 q28 q66)
                                                            have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q39) rfl
                                                            have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q30) rfl
                                                            have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q44) rfl
                                                            have q148 := @Cash.Proof.mulL ℝ _ q60 q135 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q31 q68 q69 q146 q147 (@Cash.Proof.aj ℝ q4 q31 q68)
                                                            have q149 := @Cash.Proof.mulL ℝ _ q59 q136 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q40 q69 q70 q145 q148 (@Cash.Proof.aj ℝ q4 q40 q69)
                                                            have q150 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node q130 q128) (Cash.Proof.node q59 q136) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q67 q70 q71 q144 q149
                                                              (@Cash.Proof.aj ℝ q4 q67 q70)
                                                            have q151 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q124 q139) q150
                                                            have q153 := fun (q65 : Cash.Proof.Holds Cash.Proof.Kind.gt q71) => have q152 := (Cash.Proof.hadd _ _ _ _ _ q65 (Cash.Proof.heqMul _ _ _ q151 q139)
                                                              (@Cash.Proof.both ℝ _ q67 q70 _ _ _ _ _ q56 (@Cash.Proof.both ℝ _ q40 q69 q59 q136 _ _ _ q57 (@Cash.Proof.both ℝ _ q31 q68 q60 q135 _ _ _ q58 q101
                                                              (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q152 :)
                                                            have q155 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q156 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q157 := @Cash.Proof.both ℝ _ q53 q54 q38 q29 Cash.Proof.z Cash.Proof.z Cash.Proof.z q156 q74 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q158 := @Cash.Proof.both ℝ _ q130 q128 q28 q66 Cash.Proof.z Cash.Proof.z Cash.Proof.z q155 q157 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q159 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q160 := @Cash.Proof.cLeaf ℝ q4 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q161 := @Cash.Proof.both ℝ _ q60 q135 q31 q68 Cash.Proof.z Cash.Proof.z Cash.Proof.z q160 q45 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q162 := @Cash.Proof.both ℝ _ q59 q136 q40 q69 Cash.Proof.z Cash.Proof.z Cash.Proof.z q159 q161 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q163 := @Cash.Proof.both ℝ _ (Cash.Proof.node q130 q128) (Cash.Proof.node q59 q136) q67 q70 Cash.Proof.z Cash.Proof.z Cash.Proof.z q158 q162
                                                              (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                            have q165 := fun (q1 : ¬t = q2) => have q154 := (Or.resolve_left (Or.imp q48 q64 (Cash.Proof.neCases _ _ _ q1)) q153 :);
                                                              (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q154 q124 q163) :)
                                                            exact Classical.byContradiction q165),by (set_option backward.isDefEq.respectTransparency false in
                                                                                                      let q2 := (1 - r) * a + r * b
                                                                                                      have q5 := fun (q1 : ¬q2 - 1 < q2) => have q3 : (q2 : ℝ) ≤ (q2 - 1) := ((not_lt.mp q1) :);
                                                                                                        (lt_irrefl _ (by linear_combination q3 : (0 : ℝ) < 0) :)
                                                                                                      exact Classical.byContradiction q5)⟩)⟩

end World
end OAI.NumberTheory.RankCircuits.Virtual
