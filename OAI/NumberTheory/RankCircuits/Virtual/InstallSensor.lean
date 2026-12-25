-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Virtual.Sensor
public import OAI.NumberTheory.RankCircuits.Virtual.Charge

/-!
# Paying for a sensor
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip NumberField MeasureTheory Momentum

variable {K α : Type} [Field K] {m : Sensor K α} {x d : ℝ}
  {F : Frame S} {v : K →+* L}

abbrev slide (m : Sensor K α) (d) := { m with center := m.center + d }

lemma Interior.lo (h : Interior m x) : 0 < m.lo x :=
  div_pos (mul_pos m.band.pos h.size) (sub_pos.mpr h.2)

lemma Interior.hi (h : Interior m x) : 0 < m.hi x :=
  div_pos (mul_pos m.band.pos' h.size) (sub_pos.mpr h.1)

lemma Interior.band (h : Interior m x) (r) :
    0 < m.tent x r ↔ r ∈ Ioo (m.lo x) (m.hi x) := by
  rw [Sensor.tent, lt_min_iff,mem_Ioo,Sensor.lo, Sensor.hi,
    div_lt_iff₀ (sub_pos.mpr h.2), lt_div_iff₀ (sub_pos.mpr h.1)]
  constructor <;> intro <;> constructor <;> (first
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2
                                                let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre m.size 1 Cash.Proof.eps)
                                                have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m.band.a _ _ _ 1 q3) rfl
                                                have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.band.a) (@Cash.Proof.normAtom ℝ q2 m.size) q4
                                                have q6 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps)
                                                have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL r _ _ _ 1 q6) rfl
                                                have q8 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Sensor.plus m) 1 Cash.Proof.eps)
                                                have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q8) rfl
                                                have q10 := Cash.Proof.mulR _ _ _ _ _ _ q7 q9 (@Cash.Proof.ajs ℝ _ _ _)
                                                have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) (@Cash.Proof.normSub ℝ _ _ x _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ x _ _
                                                  (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q10
                                                have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 1 (Cash.Proof.pre (Sensor.plus m) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 1 (Cash.Proof.pre x 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                have q15 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q11 q14) (@Cash.Proof.aj ℝ _ _ _)
                                                have q17 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps)
                                                have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR r _ _ _ 1 q17) rfl
                                                have q19 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Sensor.plus m) 1 Cash.Proof.eps)
                                                have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR r _ _ _ 1 q19) rfl
                                                have q21 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs ℝ _ _ _)
                                                have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ x _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x)
                                                  (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 r) q21
                                                have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre m.band.a 1 (Cash.Proof.pre m.size 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q24 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 (Cash.Proof.pre (Sensor.plus m) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                  (Cash.Proof.pre r 1 (Cash.Proof.pre x 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m.band.a 1 (Cash.Proof.pre m.size 1 Cash.Proof.eps)))
                                                have q25 := Cash.Proof.normSub _ _ _ _ _ q22 (Cash.Proof.normNeg _ _ _ q5 q23) q24
                                                have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                have q27 := Cash.Proof.normSub _ _ _ _ _ q25 q26 (@Cash.Proof.azr ℝ _ _)
                                                have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (And.left qi2)
                                                have q30 := fun (q1 : ¬m.band.a * m.size < r * (Sensor.plus m - x)) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (Cash.Proof.negLT _ _ _ q1) :);
                                                  have q29 := (Cash.Proof.hadd _ _ _ _ _ q16 q28 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                  (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q29 :)
                                                exact Classical.byContradiction q30)
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2
                                                let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps)
                                                have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q3) rfl
                                                have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Sensor.minus m) 1 Cash.Proof.eps)
                                                have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL r _ _ _ 1 q5) rfl
                                                have q7 := Cash.Proof.mulR _ _ _ _ _ _ q4 q6 (@Cash.Proof.aj ℝ _ _ _)
                                                have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) (@Cash.Proof.normSub ℝ _ x _ _ _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                  (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) q7
                                                have q9 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre m.size 1 Cash.Proof.eps)
                                                have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m.band.b _ _ _ 1 q9) rfl
                                                have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.band.b) (@Cash.Proof.normAtom ℝ q2 m.size) q10
                                                have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre m.band.b 1 (Cash.Proof.pre m.size 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q13 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q11 q12) (@Cash.Proof.ajs ℝ _ _ _)
                                                have q15 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps)
                                                have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR r _ _ _ 1 q15) rfl
                                                have q17 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Sensor.minus m) 1 Cash.Proof.eps)
                                                have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR r _ _ _ 1 q17) rfl
                                                have q19 := Cash.Proof.mulL _ _ _ _ _ _ q16 q18 (@Cash.Proof.aj ℝ _ _ _)
                                                have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ x _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x)
                                                  (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 r) q19
                                                have q21 := Cash.Proof.normAdd _ _ _ _ _ q20 q11 (@Cash.Proof.ajs ℝ _ _ _)
                                                have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                have q23 := Cash.Proof.normSub _ _ _ _ _ q21 q22 (@Cash.Proof.azr ℝ _ _)
                                                have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (And.right qi2)
                                                have q26 := fun (q1 : ¬r * (x - Sensor.minus m) < m.band.b * m.size) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (Cash.Proof.negLT _ _ _ q1) :);
                                                  have q25 := (Cash.Proof.hadd _ _ _ _ _ q14 q24 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                  (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q25 :)
                                                exact Classical.byContradiction q26)
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2
                                                let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                have q4 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q3) rfl
                                                have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Sensor.plus m) _ _ _ 1 q3) rfl
                                                have q6 := Cash.Proof.mulL _ _ _ _ _ _ q4 q5 (@Cash.Proof.aj ℝ _ _ _)
                                                have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ x _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x)
                                                  (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 r) q6
                                                have q8 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre m.size 1 Cash.Proof.eps)
                                                have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m.band.a _ _ _ 1 q8) rfl
                                                have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.band.a) (@Cash.Proof.normAtom ℝ q2 m.size) q9
                                                have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre m.band.a 1 (Cash.Proof.pre m.size 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q12 := Cash.Proof.normSub _ _ _ _ _ q7 (Cash.Proof.normNeg _ _ _ q10 q11) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Sensor.plus m) 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre m.band.a 1 (Cash.Proof.pre m.size 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                have q17 := Cash.Proof.both _ _ _ _ _ _ _ q16 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q12 q17) (@Cash.Proof.azl ℝ _ _)
                                                have q20 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR x _ _ _ 1 q20) rfl
                                                have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Sensor.plus m) _ _ _ 1 q20) rfl
                                                have q23 := Cash.Proof.mulR _ _ _ _ _ _ q21 q22 (@Cash.Proof.aj ℝ _ _ _)
                                                have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) (@Cash.Proof.normSub ℝ _ _ x _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ x _ _
                                                  (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q23
                                                have q25 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q10 q11) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (And.left qi2)
                                                have q28 := fun (q1 : ¬0 < (Sensor.plus m - x) * r - m.band.a * m.size) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
                                                  have q27 := (Cash.Proof.hadd _ _ _ _ _ q19 q26 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q11
                                                  (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q27 :)
                                                exact Classical.byContradiction q28)
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2
                                                let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                have q4 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q3) rfl
                                                have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Sensor.minus m) _ _ _ 1 q3) rfl
                                                have q6 := Cash.Proof.mulL _ _ _ _ _ _ q4 q5 (@Cash.Proof.aj ℝ _ _ _)
                                                have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ x _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x)
                                                  (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 r) q6
                                                have q8 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre m.size 1 Cash.Proof.eps)
                                                have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m.band.b _ _ _ 1 q8) rfl
                                                have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.band.b) (@Cash.Proof.normAtom ℝ q2 m.size) q9
                                                have q11 := Cash.Proof.normAdd _ _ _ _ _ q7 q10 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Sensor.minus m) 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre m.band.b 1 (Cash.Proof.pre m.size 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                have q16 := Cash.Proof.both _ _ _ _ _ _ _ q15 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q11 q16) (@Cash.Proof.azl ℝ _ _)
                                                have q19 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR x _ _ _ 1 q19) rfl
                                                have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (Sensor.minus m) _ _ _ 1 q19) rfl
                                                have q22 := Cash.Proof.mulR _ _ _ _ _ _ q20 q21 (@Cash.Proof.aj ℝ _ _ _)
                                                have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) (@Cash.Proof.normSub ℝ _ x _ _ _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                  (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) q22
                                                have q24 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Sensor.minus m) 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                have q27 := Cash.Proof.normSub _ _ _ _ _ q10 (Cash.Proof.normNeg _ _ _ q23 q26) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (And.right qi2)
                                                have q30 := fun (q1 : ¬0 < (Sensor.minus m - x) * r + m.band.b * m.size) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
                                                  have q29 := (Cash.Proof.hadd _ _ _ _ _ q18 q28 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q24 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                  (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) q25 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q29 :)
                                                exact Classical.byContradiction q30))

lemma slide_tent (m : Sensor K α) (d x r) :
    (slide m d).tent x r = m.tent x r + d*r := by
  unfold Sensor.tent Sensor.plus Sensor.minus
  simp only [← min_add_add_right]
  congr 1 <;> ring


lemma toll (F : Frame S) (h : Interior m x) (hd : 0 ≤ d) :
    ∃ g : F.M → ℝ, Integrable g (Λ F.M) ∧ (∀ k, 0 ≤ g k) ∧
      (∀ k : F.M, 0 < m.tent x k.fst → d*k.fst ≤ g k) ∧
      ∫ k, g k ∂(Λ F.M) ≤ d * max 0 (Real.log (m.hi x / m.lo x)) := by
  rcases lt_or_ge (m.lo x) (m.hi x) with l|l
  · let i : Band := ⟨_,_,h.lo,l⟩
    obtain ⟨a,b⟩ := charge_info (F.slab_window i) 0 d
    refine ⟨_,a,charge_nn (fun k hk => by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                           have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
                                           have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q3 q4
                                           have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 hd
                                           have q7 := Interior.lo h
                                           have q8 := @Cash.Proof.normAtom ℝ q2 (@Band.a ({ a := Sensor.lo m x, b := Sensor.hi m x, pos := q7, lt := l }))
                                           have q9 := @Cash.Proof.cLeaf ℝ q2 (@Cash.Proof.pre ℝ _ (@Band.a ({ a := Sensor.lo m x, b := Sensor.hi m x, pos := q7, lt := l })) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q10 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)) (@Cash.Proof.leaf ℝ _ (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ _ (@Band.a
                                             ({ a := Sensor.lo m x, b := Sensor.hi m x, pos := q7, lt := l })) 1 Cash.Proof.eps))
                                           have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (WithLp.fst k)) (Cash.Proof.normNeg _ _ _ q8 q9) q10
                                           have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (And.left hk)
                                           have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q8 q3 (@Cash.Proof.azr ℝ _ _)) (Band.pos i)
                                           have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps))
                                           have q15 := Cash.Proof.hadd _ _ _ _ _ q13 q12 (Cash.Proof.right0 _ _ _ _ _ q9 q14)
                                           have q16 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
                                           have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q16) rfl
                                           have q18 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q6 q15 q17
                                           have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.normMul ℝ _ d _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) (@Cash.Proof.normAtom ℝ q2
                                             (WithLp.fst k)) q17) (@Cash.Proof.azl ℝ _ _)) q19
                                           have q21 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)))
                                           have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q20 q21
                                           have q25 := fun (q1 : ¬0 ≤ 0 + d * WithLp.fst k) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (Cash.Proof.negLE _ _ _ q1) :);
                                             have q24 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q18 q23 q19 :); (Cash.Proof.hfalse q24 :)
                                           exact Classical.byContradiction q25)), fun k hk => ?_, ?_⟩
    · rw [charge,indicator_of_mem (show k ∈ F.slab i from (h.band _).mp hk), zero_add]
    · rw [b,fee,mul_zero,zero_add,F.moment_slab,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) hd
  · refine ⟨fun _ => 0, integrable_zero _ _ _, fun _ => le_rfl, ?_, by rw [integral_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                                                            rename_i qi1
                                                                                            let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                            have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                            have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
                                                                                            have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q3 q4
                                                                                            have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 hd
                                                                                            have q7 := @Cash.Rules.max_rule ℝ q2 0 (Real.log (Sensor.hi m x / Sensor.lo m x))
                                                                                            have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q3 (@Cash.Proof.azr ℝ _ _))
                                                                                              (And.left q7)
                                                                                            have q9 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (max 0 (Real.log (Sensor.hi m x / Sensor.lo m x))) 1 Cash.Proof.eps)
                                                                                            have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q9) (@Eq.refl Bool true)
                                                                                            have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) (@Cash.Proof.normAtom ℝ _ _) q10
                                                                                            have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 (Cash.Proof.pre (max 0 (Real.log (Sensor.hi m x / Sensor.lo m x))) 1 Cash.Proof.eps))
                                                                                              (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                            have q13 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre (max 0 (Real.log
                                                                                              (Sensor.hi m x / Sensor.lo m x))) 1 Cash.Proof.eps)))
                                                                                            have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q11 q12) q13
                                                                                            have q17 := fun (q1 : ¬0 ≤ d * max 0 (Real.log (Sensor.hi m x / Sensor.lo m x))) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14
                                                                                              (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q16 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q8 q10) q15 q12 :);
                                                                                              (Cash.Proof.hfalse q16 :)
                                                                                            exact Classical.byContradiction q17)⟩
    simp [h.band, Ioo_eq_empty_of_le l]

namespace World
variable [Finite α] [Nonempty α] {W : World S v α} {f : Fence F} {z : Sig S L α}

lemma e_smaller {U V : Set F.M} (u : IsCell U) (v : IsCell V) (sub : U ⊆ V)
    (a : W.A x) : W.e x F U (W.e x F V a) = W.e x F U a := by
  simpa only [inter_eq_left.mpr sub] using! (W.action x).inter F u v a

abbrev Known (W : World S v α) (m : Sensor K α) (x) (F : Frame S) :=
  Slabs (W.profile x) (readWord S v m) F (m.lo x) (m.hi x) (m.tent x)

variable {y b : ℝ}

lemma Piece.endpoint (p : W.Piece m x f z) (h : Interior m x)
    (known : W.Known m x F) (e : W.Eval y z)
    (side : ∀ k ∈ f.side, m.tent x k.fst = b+(y-x)*k.fst) :
    W.Weak z (S.core y) b := by
  apply e.weak
  rw [← p.steep.fixed p.ne e]
  have cell := (Path.single _ p.ne).cell
  refine across F h.lo h.hi (glue (W.action y) F (W.val y z) _) cell ?_ ?_
  · intro V v sub out
    refine transport_bound p.tap.eval e v ((W.contraction x F v _).trans p.tap.norm_le)
      (fun k hk => ?_)
    rw [← side k (sub hk)]
    exact not_lt.mp (fun a => out k hk ((h.band _).mp a))
  · intro V lt v sub inside
    let i : Band := ⟨_,_,h.lo,lt⟩
    have vs : V ⊆ F.slab i := fun k => inside k
    refine recover p.tap.eval e ⟨v,i,vs⟩ ?_
    intro U u uv t ht
    have a := via_slabs (W.realistic x) (by unfold Sensor.tent; fun_prop) i known
      U (uv.trans vs) u t (fun k hk => (ht k hk).trans (side k (sub (uv hk))).ge)
    rw [profile,W.value_cut] at a
    rw [← p.eq,e_smaller u cell (uv.trans sub)]
    exact a

lemma Piece.pay (p : W.Piece m x f z) (h : Interior m x)
    (known : W.Known m x F) (e : W.Eval y z)
    (side : ∀ k ∈ f.side, m.tent x k.fst = b+(y-x)*k.fst)
    (low : Away {f} ∨ b < 0) {y'} (eq : y' = y + d) (e' : W.Eval y' z)
    {g} (hg : Integrable g (Λ F.M)) (nn : ∀ k, 0 ≤ g k)
    (ok : ∀ k : F.M, 0 < (slide m d).tent x k.fst → d*k.fst ≤ g k) :
    W.Can (∫ k, f.side.indicator g k ∂Λ F.M) (Lit z (rod (S.core y') b)) := by
  have a := p.tap.weak
  have c := p.endpoint h known e side
  rw [← site_core F] at a c
  have s := Path.single _ p.ne
  refine (keeps_singleton.mpr p.steep).guard.improve e' a c b low _
    (hg.indicator s.cell.isOpen.measurableSet)
    (indicator_nonneg (fun k _ => nn k)) ?_
  rw [s.eq]
  intro k hk
  rw [real_inner_smul_left, real_inner_smul_left, F.inner_H,indicator_of_mem hk, eq]
  by_cases ht : 0 < (slide m d).tent x k.fst
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := WithLp.fst k
     let q3 := max (0 + x * q2) (b + y * q2)
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps)
     have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL y _ _ _ 1 q5) rfl
     have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 y) (@Cash.Proof.normAtom ℝ q4 q2) q6
     have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q7 (@Cash.Proof.aj ℝ _ _ _)
     let q9 := Cash.Proof.pre b 1 Cash.Proof.eps
     have q10 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q11 := Cash.Proof.pre y 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)
     have q12 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.both _ _ _ _ _ _ _ q10 q12 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     have q16 := @Cash.Proof.ajs ℝ q4 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
     have q17 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (Cash.Proof.normNeg _ _ _ q8 q13) (Cash.Proof.right0 _ _ _ _ _ q16 q17)
     have q19 := @Cash.Rules.max_rule ℝ q4 (0 + x * q2) (b + y * q2)
     have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (And.left (And.right q19))
     let q21 := Cash.Proof.pre d 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)
     have q22 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ d q2 _ _ _ (@Cash.Proof.normAtom ℝ _ d) (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ d _ _ _ 1 q5) rfl)) q22
     have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (g k)) q23 (@Cash.Proof.ajs ℝ _ _ _)
     have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (ok _ ht)
     have q26 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
     have q27 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 y) (@Cash.Proof.normAtom ℝ q4 d) q26
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q5) rfl
     have q29 := Cash.Proof.mulL _ _ _ _ _ _ q6 q28 (@Cash.Proof.aj ℝ _ _ _)
     have q30 := Cash.Proof.normMul _ _ _ _ _ q27 (@Cash.Proof.normAtom ℝ q4 q2) q29
     have q31 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q30 (@Cash.Proof.aj ℝ _ _ _)
     let q32 := Cash.Proof.pre (g k) 1 Cash.Proof.eps
     have q33 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) q15
     have q34 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (g k)) (@Cash.Proof.normAtom ℝ q4 q3) q33
     have q35 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q36 := @Cash.Proof.cLeaf ℝ q4 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
     let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
     have q39 := @Cash.Proof.both ℝ _ q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) q37 q38 Cash.Proof.z Cash.Proof.z Cash.Proof.z q35 q36 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q40 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q37
     let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     let q43 := Cash.Proof.node q41 q42
     let q44 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q37
     have q45 := @Cash.Proof.aj ℝ q4 q44 (Cash.Proof.node q43 q38)
     have q46 := Cash.Proof.both _ _ _ _ _ _ _ q40 (@Cash.Proof.aj ℝ q4 q43 q38) q45
     have q47 := Cash.Proof.normSub _ _ _ _ _ q31 (Cash.Proof.normNeg _ _ _ q34 q39) q46
     have q49 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q50 := @Cash.Proof.right1 ℝ _ q41 q42 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) Cash.Proof.z q41 q49 (@Cash.Proof.azr ℝ q4 q41)
     have q51 := Cash.Proof.both _ _ _ _ _ _ _ q50 q36 (@Cash.Proof.azr ℝ q4 q41)
     have q52 := Cash.Proof.right1 _ _ _ _ _ q51 (@Cash.Proof.aj ℝ q4 q44 q41)
     have q54 := fun (q1 : ¬b + (y + d) * q2 ≤ g k + q3) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q47 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q53 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20
       (Cash.Proof.hadd _ _ _ _ _ q25 q48 q52) (@Cash.Proof.both ℝ _ _ _ q44 q41 _ _ _ (@Cash.Proof.both ℝ _ _ q15 _ q37 _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) q35 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl)
       (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q53 :)
     exact Classical.byContradiction q54)
  · rw [slide_tent, side k hk] at ht
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := WithLp.fst k
     let q3 := max (0 + x * q2) (b + y * q2)
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q5 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre x 1 Cash.Proof.eps)
     have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q5) rfl
     have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 x) (@Cash.Proof.normAtom ℝ q4 q2) q6
     have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q7 (@Cash.Proof.azl ℝ _ _)
     let q9 := Cash.Proof.pre q2 1 (Cash.Proof.pre x 1 Cash.Proof.eps)
     have q10 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q11 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q12 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (Cash.Proof.normNeg _ _ _ q8 q10) q12
     have q14 := @Cash.Rules.max_rule ℝ q4 (0 + x * q2) (b + y * q2)
     have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (And.left q14)
     let q16 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q17 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
     have q19 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
     have q21 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.aj ℝ _ _ _)
     have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ y d _ _ _ (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.normAtom ℝ _ d) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q4 q2) q21
     have q23 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q22 (@Cash.Proof.aj ℝ _ _ _)
     have q24 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (g k)) (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.ajs ℝ _ _ _)
     have q25 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q26 := Cash.Proof.pre (g k) 1 Cash.Proof.eps
     have q27 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     have q29 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) Cash.Proof.z Cash.Proof.z Cash.Proof.z q25 q27 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q30 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) q28
     let q31 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 q16)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 q16))
     have q32 := @Cash.Proof.aj ℝ q4 q31 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
     have q33 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) q28) (Cash.Proof.node q31 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26))
     have q34 := Cash.Proof.normSub _ _ _ _ _ q23 (Cash.Proof.normNeg _ _ _ q24 q29) (Cash.Proof.both _ _ _ _ _ _ _ q30 q32 q33)
     have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q37 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
     have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (g k)) q36 q37
     have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 (nn k)
     have q41 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q41
     have q43 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
     have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 y) q42 q43
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q5) rfl
     have q46 := Cash.Proof.mulL _ _ _ _ _ _ q45 q18 (@Cash.Proof.ajs ℝ _ _ _)
     have q47 := Cash.Proof.normMul _ _ _ _ _ q44 (@Cash.Proof.normAtom ℝ q4 q2) q46
     have q48 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q47 (@Cash.Proof.aj ℝ _ _ _)
     have q49 := Cash.Proof.normAdd _ _ _ _ _ q48 (@Cash.Proof.normMul ℝ _ d q2 _ _ _ (@Cash.Proof.normAtom ℝ _ d) (@Cash.Proof.normAtom ℝ q4 q2) q20) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ q31 _
       (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q31 _)) (@Cash.Proof.aj ℝ _ _ _))
     have q50 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q51 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q52 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre y 1 q16) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q53 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre d 1 q16) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q55 := Cash.Proof.both _ _ _ _ _ _ _ q54 q51 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q56 := Cash.Proof.both _ _ _ _ _ _ _ q50 q55 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q49 q56) (@Cash.Proof.azl ℝ _ _)
     have q58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 (@Cash.Proof.negLT ℝ _ _ _ ht)
     have q61 := fun (q1 : ¬b + (y + d) * q2 ≤ g k + q3) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q40 := (Cash.Proof.hadd _ _ _ _ _ q35 q39 (@Cash.Proof.left1 ℝ _ _ _ _ q31 _
       (@Cash.Proof.left1 ℝ _ q31 _ _ _ q31 (@Cash.Proof.cLeaf ℝ _ q26 _ _ rfl) (@Cash.Proof.azr ℝ _ q31)) (@Cash.Proof.aj ℝ _ _ q31)) :); have q59 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q40 q58
       (@Cash.Proof.both ℝ _ _ q31 _ _ q28 _ _ (@Cash.Proof.left0 ℝ _ _ q28 _ _ q28 q50 (@Cash.Proof.azl ℝ _ q28)) (@Cash.Proof.right0 ℝ _ _ _ q31 _ _ q54 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q28 _)) :);
       have q60 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q59 (@Cash.Proof.both ℝ _ _ _ q28 _ _ _ _ q25 q51 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q60 :)
     exact Classical.byContradiction q61)

lemma pay_sensor {w : Sig S L α} {r l : ℝ}
    (cz : W.Can r (Lit z (rod (S.core m.plus) (rightH m))))
    (cw : W.Can l (Lit w (rod (S.core m.minus) (leftH m))))
    (sum : reading v m = z+w) (pos : 0 < m.size) (le : r+l ≤ b) :
    W.eng.cost (W.c + Config.sensor m) W.tape ≤ W.eng.cost W.c W.tape + b := by
  have can := (cz.pair cw (fun _ _ h e => e.mono h)).weaken le
  have good := Config.good_add.mpr ⟨W.good,Config.good_sensor.mpr pos.le⟩
  simpa using can.finish good (t:=0) (by simp [Physical,used_zero]) (fun u _ h => by
    rw [add_zero]
    exact W.eng.free_sensor W.good pos w (by rw [sum,add_sub_cancel_right]; exact h.2.and h.1))

open Fence

set_option maxHeartbeats 4000000 in
lemma pay_slide (I : Integral v) (h : Interior m x) (hr : W.c.Holds (S.core x) m.read)
    (known : W.Known m x F) (hd : 0 ≤ d) (h' : Interior (slide m d) x) :
    W.eng.cost (W.c + Config.sensor (slide m d)) W.tape ≤ W.eng.cost W.c W.tape +
      ↑(d * max 0 (Real.log ((slide m d).hi x / (slide m d).lo x))) := by
  obtain ⟨z,w,r,l,sum⟩ := slice I hr F
  obtain ⟨g,hg,nn,ok,fee⟩ := toll F h' hd
  have rr {y} := r.steep.right r.tap.eval (y:=y)
  have ll {y} := l.steep.left l.tap.eval (y:=y)
  refine pay_sensor
    (r.pay (b:=rightH m) h known (rr h.2) ?_ (.inr (neg_lt_zero.mpr (mul_pos m.band.pos h.size)))
      (by simp [Sensor.plus]; ring) (rr h'.2) hg nn ok)
    (l.pay (b:=leftH m) h known (ll h.1) ?_ (.inl ⟨_, Finset.mem_singleton_self _,
        neg_lt_zero.mpr (peak_pos m)⟩)
      (by simp [Sensor.minus]; ring) (ll h'.1) hg nn ok)
    sum h'.size ?_
  · intro k hk
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     let q2 := WithLp.fst k
     let q3 := rightH m + (Sensor.plus m - x) * q2
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q5 := m.band.a
     let q6 := m.band.b
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q8 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q7
     have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) (@Cash.Proof.normAtom ℝ q4 q6) (@Cash.Proof.aj ℝ _ _ _)
     have q10 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q5 1 Cash.Proof.eps)
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q10 rfl
     let q12 := Cash.Proof.pre q6 1 Cash.Proof.eps
     have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q12) rfl
     have q14 := Cash.Proof.mulL _ _ _ _ _ _ q11 q13 (@Cash.Proof.aj ℝ _ _ _)
     have q15 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (q5 + q6) 2) (Cash.Proof.normMul _ _ _ _ _ q9 q8 q14)
     let q16 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q17 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q17
     have q19 := Cash.Proof.normSub _ _ _ _ _ q15 q18 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (@Iff.mp _ _ (@east_side S F _ k) hk)
     let q21 := m.size
     have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q23 := Cash.Proof.pre q21 1 Cash.Proof.eps
     have q24 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23)
     have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q21) q22 q24
     have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Interior.size h)
     have q27 := Cash.Proof.preR q21 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q16)
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
     have q29 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q23)
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q29 rfl
     let q31 := Cash.Proof.pre q21 1 q16
     let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
     let q33 := Cash.Proof.pre q5 1 q23
     let q34 := Cash.Proof.leaf ⟨1, 0, 1⟩ q33
     have q35 := Cash.Proof.mulL _ _ _ _ _ _ q28 q30 (@Cash.Proof.ajs ℝ q4 q32 q34)
     have q36 := Cash.Proof.preR q21 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q12)
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q36 rfl
     let q38 := Cash.Proof.pre q21 1 q12
     have q39 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q34 q32) (Cash.Proof.leaf ⟨1, 0, 1⟩ q38)
     have q40 := Cash.Proof.hmul _ _ _ _ _ q20 q26 (Cash.Proof.mulL _ _ _ _ _ _ q35 q37 q39)
     have q42 := Cash.Proof.preL q21 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
     have q44 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q44 rfl
     have q46 := Cash.Proof.preL m.center _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
     let q48 := Cash.Proof.pre m.center 1 q16
     let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
     let q50 := Cash.Proof.pre x 1 q16
     let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
     have q52 := Cash.Proof.mulL _ _ _ _ _ _ q47 q45 (@Cash.Proof.aj ℝ q4 q49 q51)
     let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
     let q54 := Cash.Proof.node q49 q51
     have q55 := Cash.Proof.mulL _ _ _ _ _ _ q43 q52 (@Cash.Proof.aj ℝ q4 q53 q54)
     have q56 := Cash.Proof.normMul (Sensor.plus m - x) _ _ _ _ (@Cash.Proof.normSub ℝ _ _ x _ _ _ (@Cash.Proof.normAdd ℝ _ _ q21 _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q4 q21) (@Cash.Proof.ajs ℝ _ _ _))
       (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.normAtom ℝ q4 q2) q55
     have q57 := @Cash.Proof.cLeaf ℝ q4 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ q5 q21 _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) (@Cash.Proof.normAtom ℝ q4 q21) (@Cash.Proof.mLeaf ℝ _ _ q23 q33 _ _ _ q29 rfl)) q57
     let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
     let q60 := Cash.Proof.node q59 q53
     have q61 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q59 q53) (@Cash.Proof.aj ℝ q4 q60 q54)
     let q62 := (Sensor.plus m - x) * q2 - q5 * q21
     let q63 := (Sensor.minus m - x) * q2 + q6 * q21
     let q64 := min q62 q63
     let q65 := Cash.Proof.pre q64 1 Cash.Proof.eps
     have q66 := @Cash.Proof.cLeaf ℝ q4 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q64) q66
     let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
     let q69 := Cash.Proof.node q54 q68
     have q70 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q54 q68) (@Cash.Proof.aj ℝ q4 q60 q69)
     have q71 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q58 q56 q61) q67 q70
     have q72 := fun (q41 : Cash.Proof.cmp Cash.Proof.Kind.gt (Sensor.tent m x q2) q3) => Cash.Proof.certify _ _ _ _ q71 q41
     have q74 := @Cash.Proof.cLeaf ℝ q4 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q75 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
     have q77 := @Cash.Proof.both ℝ _ q59 q53 q76 q32 Cash.Proof.z Cash.Proof.z Cash.Proof.z q74 q75 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q78 := @Cash.Proof.cLeaf ℝ q4 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q79 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
     let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
     have q82 := @Cash.Proof.both ℝ _ q49 q51 q80 q81 Cash.Proof.z Cash.Proof.z Cash.Proof.z q78 q79 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q83 := Cash.Proof.both _ _ _ _ _ _ _ q77 q82 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q84 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q58 q56 q61) q83
     have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q64) q84 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q86 := fun (q73 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (Sensor.tent m x q2)) => Cash.Proof.certify _ _ _ _ q85 q73
     let q88 := Cash.Proof.node q76 q32
     let q89 := Cash.Proof.node q80 q81
     let q90 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
     let q91 := Cash.Proof.node q89 q90
     let q92 := Cash.Proof.node q88 q91
     have q93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q59 _ q56 q58 (@Cash.Proof.left0 ℝ _ q53 q54 q59 q60 _ (@Cash.Proof.ajs ℝ _ q53 q59) (@Cash.Proof.aj ℝ q4 q60 q54))) q67 q70
     have q94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q93 (And.left (@Cash.Rules.min_rule ℝ q4 q62 q63))
     have q95 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q96 := @Cash.Proof.both ℝ _ q76 q32 q59 q53 Cash.Proof.z Cash.Proof.z Cash.Proof.z q57 q95 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q97 := @Cash.Proof.cLeaf ℝ q4 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q98 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q99 := @Cash.Proof.both ℝ _ q80 q81 q49 q51 Cash.Proof.z Cash.Proof.z Cash.Proof.z q97 q98 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q100 := @Cash.Proof.both ℝ _ q89 q90 q54 q68 Cash.Proof.z Cash.Proof.z Cash.Proof.z q99 q66 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q101 := @Cash.Proof.both ℝ _ q88 q91 q60 q69 Cash.Proof.z Cash.Proof.z Cash.Proof.z q96 q100 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q103 := fun (q87 : Cash.Proof.Holds Cash.Proof.Kind.gt q92) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q87 q94 q101)
     have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q65) rfl
     have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q48) (@Eq.refl Bool true)
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q50) rfl
     let q108 := Cash.Proof.leaf ⟨1, 0, 1⟩ q48
     let q109 := Cash.Proof.leaf ⟨0, 1, 1⟩ q50
     have q110 := Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@Cash.Proof.aj ℝ q4 q108 q109)
     let q111 := Cash.Proof.node q108 q109
     let q112 := Cash.Proof.leaf ⟨0, 1, 1⟩ q65
     have q113 := Cash.Proof.mulL _ _ _ _ _ _ q110 q105 (@Cash.Proof.aj ℝ q4 q111 q112)
     have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q33) rfl
     have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q31) (@Eq.refl Bool true)
     let q116 := Cash.Proof.leaf ⟨0, 1, 1⟩ q33
     let q117 := Cash.Proof.leaf ⟨1, 0, 1⟩ q31
     have q118 := Cash.Proof.mulL _ _ _ _ _ _ q114 q115 (@Cash.Proof.aj ℝ q4 q116 q117)
     have q119 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q116 q117) (Cash.Proof.node q111 q112)
     let q122 := min q62 q63
     have q124 := fun (q121 : q122 = q62) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q93 q121
     have q126 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q127 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q126
     have q128 := @Cash.Proof.cLeaf ℝ q4 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q129 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q21) q128
     have q130 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 m.center) q129 (@Cash.Proof.ajs ℝ _ _ _)
     have q131 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m.center 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
     let q132 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m.center 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
     have q133 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q132
     have q134 := Cash.Proof.normSub _ _ _ _ _ q130 q127 (Cash.Proof.left1 _ _ _ _ _ q131 q133)
     have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
     have q136 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q132 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q32 q54 (Cash.Proof.node q32 q54) q135 q52 (@Cash.Proof.aj ℝ q4 q32 q54)
     have q137 := Cash.Proof.normMul (Sensor.minus m - x) _ _ _ _ q134 (@Cash.Proof.normAtom ℝ q4 q2) q136
     have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
     let q139 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
     have q140 := @Cash.Proof.normMul ℝ _ q6 q21 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) q139 (@Cash.Proof.normAtom ℝ q4 q6) (@Cash.Proof.normAtom ℝ q4 q21) q138
     have q141 := @Cash.Proof.aj ℝ q4 q32 (Cash.Proof.node q54 q139)
     have q142 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q54 q139) q141
     have q143 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q137 q140 q142) q67 (@Cash.Proof.left1 ℝ _ q32 _ q68 _ _ (@Cash.Proof.left1 ℝ _ q54 q139 q68 _ _ (@Cash.Proof.ajs ℝ _ q139 q68) (@Cash.Proof.aj ℝ _ q54 _))
       (@Cash.Proof.aj ℝ _ q32 _))
     have q145 := fun (q125 : q122 = q63) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q143 q125
     have q146 := And.right (And.right (@Cash.Rules.min_rule ℝ q4 q62 q63))
     have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q33) rfl
     have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q31) rfl
     have q150 := @Cash.Proof.mulL ℝ _ q59 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q76 q32 q88 q148 q149 (@Cash.Proof.aj ℝ q4 q76 q32)
     have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q48) rfl
     have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q50) rfl
     have q153 := @Cash.Proof.mulL ℝ _ q49 q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q80 q81 q89 q151 q152 (@Cash.Proof.aj ℝ q4 q80 q81)
     have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q65) rfl
     have q155 := @Cash.Proof.mulL ℝ _ q54 q68 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q89 q90 q91 q153 q154 (@Cash.Proof.aj ℝ q4 q89 q90)
     have q156 := @Cash.Proof.mulL ℝ _ q60 q69 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q88 q91 q92 q150 q155 (@Cash.Proof.aj ℝ q4 q88 q91)
     have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q31) rfl
     have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q48) rfl
     have q161 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q50) rfl
     let q162 := Cash.Proof.leaf ⟨0, 1, 1⟩ q48
     let q163 := Cash.Proof.leaf ⟨1, 0, 1⟩ q50
     have q164 := Cash.Proof.mulL _ _ _ _ _ _ q160 q161 (@Cash.Proof.aj ℝ q4 q162 q163)
     have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q65) rfl
     have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q38) (@Eq.refl Bool true)
     let q167 := Cash.Proof.leaf ⟨1, 0, 1⟩ q65
     let q168 := Cash.Proof.leaf ⟨0, 1, 1⟩ q38
     have q169 := Cash.Proof.mulL _ _ _ _ _ _ q165 q166 (@Cash.Proof.aj ℝ q4 q167 q168)
     let q170 := Cash.Proof.node q162 q163
     let q171 := Cash.Proof.node q167 q168
     have q172 := Cash.Proof.mulL _ _ _ _ _ _ q164 q169 (@Cash.Proof.aj ℝ q4 q170 q171)
     have q173 := @Cash.Proof.aj ℝ q4 q117 (Cash.Proof.node q170 q171)
     have q175 := @Cash.Proof.cLeaf ℝ q4 q48 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q176 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q177 := @Cash.Proof.both ℝ _ q108 q109 q162 q163 Cash.Proof.z Cash.Proof.z Cash.Proof.z q175 q176 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q178 := @Cash.Proof.cLeaf ℝ q4 q65 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q179 := @Cash.Proof.right0 ℝ _ q167 q168 q112 Cash.Proof.z q168 q178 (@Cash.Proof.azl ℝ q4 q168)
     have q180 := @Cash.Proof.both ℝ _ q111 q112 q170 q171 Cash.Proof.z q168 q168 q177 q179 (@Cash.Proof.azl ℝ q4 q168)
     have q181 := @Cash.Proof.aLeaf ℝ q4 q31 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     let q182 := Cash.Proof.node q116 q53
     have q183 := @Cash.Proof.left1 ℝ _ q116 q117 q117 q53 q182 q181 (@Cash.Proof.aj ℝ q4 q116 q53)
     have q184 := Cash.Proof.both _ _ _ _ _ _ _ q183 q180 (@Cash.Proof.aj ℝ q4 q182 q168)
     have q187 := fun (q1 : ¬Sensor.tent m x q2 = q3) => have q104 := (Or.resolve_right (Or.imp q72 q86 (Cash.Proof.neCases _ _ _ q1)) q103 :); have q120 := (Cash.Proof.hmul _ _ _ _ _ q104 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q118 q113 q119) :); have q158 := (fun (q147 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q60 q69)) => have q157 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q147 q156) q104 q101 :);
       (Cash.Proof.hfalse q157 :) :); have q174 := (Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q124 q145 q146) q158) (Cash.Proof.mulL _ _ _ _ _ _ q159 q172 q173) :);
       have q185 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q120 q174 q184 :); have q186 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q40 q185 (@Cash.Proof.both ℝ _ _ _ q182 q168 _ _ _
       (@Cash.Proof.both ℝ _ q34 q32 q116 q53 _ _ _ (@Cash.Proof.cLeaf ℝ _ q33 _ _ (@Eq.refl Bool true)) q95 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q186 :)
     exact Classical.byContradiction q187)
  · intro k hk
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     let q2 := WithLp.fst k
     let q3 := leftH m + (Sensor.minus m - x) * q2
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q5 := m.band.a
     let q6 := m.band.b
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q8 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q7
     have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) (@Cash.Proof.normAtom ℝ q4 q6) (@Cash.Proof.ajs ℝ _ _ _)
     have q10 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q6 1 Cash.Proof.eps)
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q10 rfl
     let q12 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q12) rfl
     have q14 := Cash.Proof.mulL _ _ _ _ _ _ q11 q13 (@Cash.Proof.aj ℝ _ _ _)
     have q15 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (q5 + q6) 2) (Cash.Proof.normMul _ _ _ _ _ q9 q8 q14)
     have q16 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q6 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q17 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q15 q18) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (@Iff.mp _ _ (@west_side S F _ k) hk)
     let q21 := m.size
     have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q23 := Cash.Proof.pre q21 1 Cash.Proof.eps
     let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q21) q22 (@Cash.Proof.azr ℝ q4 q24)
     have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Interior.size h)
     let q27 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q28 := Cash.Proof.preR q21 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q27)
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
     have q30 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q23)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q30 rfl
     let q32 := Cash.Proof.pre q21 1 q27
     let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
     let q34 := Cash.Proof.pre q6 1 q23
     let q35 := Cash.Proof.leaf ⟨0, 1, 1⟩ q34
     have q36 := Cash.Proof.mulL _ _ _ _ _ _ q29 q31 (@Cash.Proof.ajs ℝ q4 q33 q35)
     have q37 := Cash.Proof.preR q21 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q12)
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q37 rfl
     let q39 := Cash.Proof.pre q21 1 q12
     have q40 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q35 q33) (Cash.Proof.leaf ⟨0, 1, 1⟩ q39)
     have q41 := Cash.Proof.hmul _ _ _ _ _ q20 q26 (Cash.Proof.mulL _ _ _ _ _ _ q36 q38 q40)
     have q43 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q43
     have q45 := @Cash.Proof.cLeaf ℝ q4 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q21) q45
     have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 m.center) q46 (@Cash.Proof.ajs ℝ _ _ _)
     have q48 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m.center 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
     let q49 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m.center 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
     have q50 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q49
     have q51 := Cash.Proof.normSub _ _ _ _ _ q47 q44 (Cash.Proof.left1 _ _ _ _ _ q48 q50)
     have q52 := Cash.Proof.preL q21 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q27)
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q52 rfl
     have q54 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q27)
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q54 rfl
     have q56 := Cash.Proof.preL m.center _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q27)
     have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
     let q58 := Cash.Proof.pre m.center 1 q27
     let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
     let q60 := Cash.Proof.pre x 1 q27
     let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
     have q62 := Cash.Proof.mulL _ _ _ _ _ _ q57 q55 (@Cash.Proof.aj ℝ q4 q59 q61)
     let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
     let q64 := Cash.Proof.node q59 q61
     have q65 := Cash.Proof.mulL _ _ _ _ _ _ q53 q62 (@Cash.Proof.aj ℝ q4 q63 q64)
     have q66 := Cash.Proof.normMul (Sensor.minus m - x) _ _ _ _ q51 (@Cash.Proof.normAtom ℝ q4 q2) q65
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
     have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q6) (@Cash.Proof.normAtom ℝ q4 q21) q67
     let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
     let q70 := Cash.Proof.node q69 q63
     have q71 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q69 q63) (@Cash.Proof.aj ℝ q4 q70 q64)
     let q72 := (Sensor.plus m - x) * q2 - q5 * q21
     let q73 := (Sensor.minus m - x) * q2 + q6 * q21
     let q74 := min q72 q73
     let q75 := Cash.Proof.pre q74 1 Cash.Proof.eps
     have q76 := @Cash.Proof.cLeaf ℝ q4 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q74) q76
     let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q75
     let q79 := Cash.Proof.node q64 q78
     have q80 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q64 q78) (@Cash.Proof.aj ℝ q4 q70 q79)
     have q81 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q68 q66 q71) q77 q80
     have q82 := fun (q42 : Cash.Proof.cmp Cash.Proof.Kind.gt (Sensor.tent m x q2) q3) => Cash.Proof.certify _ _ _ _ q81 q42
     have q84 := @Cash.Proof.cLeaf ℝ q4 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q85 := @Cash.Proof.cLeaf ℝ q4 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
     have q87 := @Cash.Proof.both ℝ _ q69 q63 q86 q33 Cash.Proof.z Cash.Proof.z Cash.Proof.z q84 q85 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q88 := @Cash.Proof.cLeaf ℝ q4 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q89 := @Cash.Proof.cLeaf ℝ q4 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
     let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
     have q92 := @Cash.Proof.both ℝ _ q59 q61 q90 q91 Cash.Proof.z Cash.Proof.z Cash.Proof.z q88 q89 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q93 := Cash.Proof.both _ _ _ _ _ _ _ q87 q92 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q94 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q68 q66 q71) q93
     have q95 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q74) q94 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q96 := fun (q83 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (Sensor.tent m x q2)) => Cash.Proof.certify _ _ _ _ q95 q83
     let q98 := Cash.Proof.node q86 q33
     let q99 := Cash.Proof.node q90 q91
     let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q75
     let q101 := Cash.Proof.node q99 q100
     let q102 := Cash.Proof.node q98 q101
     have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ q69 _ q66 q68 (@Cash.Proof.left0 ℝ _ q63 q64 q69 q70 _ (@Cash.Proof.ajs ℝ _ q63 q69) (@Cash.Proof.aj ℝ q4 q70 q64))) q77 q80
     have q104 := And.left (And.right (@Cash.Rules.min_rule ℝ q4 q72 q73))
     have q105 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q103 q104
     have q106 := @Cash.Proof.cLeaf ℝ q4 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q107 := @Cash.Proof.cLeaf ℝ q4 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q108 := @Cash.Proof.both ℝ _ q86 q33 q69 q63 Cash.Proof.z Cash.Proof.z Cash.Proof.z q106 q107 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q109 := @Cash.Proof.cLeaf ℝ q4 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q110 := @Cash.Proof.cLeaf ℝ q4 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q111 := @Cash.Proof.both ℝ _ q90 q91 q59 q61 Cash.Proof.z Cash.Proof.z Cash.Proof.z q109 q110 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q112 := @Cash.Proof.both ℝ _ q99 q100 q64 q78 Cash.Proof.z Cash.Proof.z Cash.Proof.z q111 q76 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q113 := @Cash.Proof.both ℝ _ q98 q101 q70 q79 Cash.Proof.z Cash.Proof.z Cash.Proof.z q108 q112 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q115 := fun (q97 : Cash.Proof.Holds Cash.Proof.Kind.gt q102) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q97 q105 q113)
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q75) rfl
     have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q58) (@Eq.refl Bool true)
     have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q60) rfl
     let q120 := Cash.Proof.leaf ⟨1, 0, 1⟩ q58
     let q121 := Cash.Proof.leaf ⟨0, 1, 1⟩ q60
     have q122 := Cash.Proof.mulL _ _ _ _ _ _ q118 q119 (@Cash.Proof.aj ℝ q4 q120 q121)
     let q123 := Cash.Proof.node q120 q121
     let q124 := Cash.Proof.leaf ⟨0, 1, 1⟩ q75
     have q125 := Cash.Proof.mulL _ _ _ _ _ _ q122 q117 (@Cash.Proof.aj ℝ q4 q123 q124)
     have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q34) rfl
     have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q32) (@Eq.refl Bool true)
     let q128 := Cash.Proof.leaf ⟨1, 0, 1⟩ q34
     let q129 := Cash.Proof.leaf ⟨0, 1, 1⟩ q32
     have q130 := Cash.Proof.mulL _ _ _ _ _ _ q126 q127 (@Cash.Proof.aj ℝ q4 q128 q129)
     have q131 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q128 q129) (Cash.Proof.node q123 q124)
     let q134 := min q72 q73
     have q135 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ q21 _ q24 _ (@Cash.Proof.normAtom ℝ q4 m.center) (@Cash.Proof.normAtom ℝ q4 q21) (@Cash.Proof.ajs ℝ _ _ q24)) q44 (@Cash.Proof.left1 ℝ _ q24 _ _ q49 _ q48
       (@Cash.Proof.aj ℝ _ q24 q49))
     have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
     have q137 := @Cash.Proof.mulL ℝ _ q24 q49 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) q33 q64 (Cash.Proof.node q33 q64) q136 q62 (@Cash.Proof.aj ℝ q4 q33 q64)
     have q138 := Cash.Proof.normMul (Sensor.plus m - x) _ _ _ _ q135 (@Cash.Proof.normAtom ℝ q4 q2) q137
     have q139 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
     have q141 := @Cash.Proof.normMul ℝ _ q5 q21 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q24 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (@Cash.Proof.normAtom ℝ q4 q5) (@Cash.Proof.normAtom ℝ q4 q21) q140
     let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     have q143 := @Cash.Proof.aj ℝ q4 q33 (Cash.Proof.node q64 q142)
     have q144 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q64 q142) q143
     have q145 := Cash.Proof.normSub _ _ _ _ _ q138 (Cash.Proof.normNeg _ _ _ q141 q139) q144
     have q146 := Cash.Proof.normSub _ _ _ _ _ q145 q77 (@Cash.Proof.left1 ℝ _ q33 _ q78 _ _ (@Cash.Proof.left1 ℝ _ q64 q142 q78 _ _ (@Cash.Proof.ajs ℝ _ q142 q78) (@Cash.Proof.aj ℝ _ q64 _)) (@Cash.Proof.aj ℝ _ q33 _))
     have q148 := fun (q133 : q134 = q72) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q146 q133
     have q151 := fun (q149 : q134 = q73) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q103 q149
     have q152 := And.right (And.right (@Cash.Rules.min_rule ℝ q4 q72 q73))
     have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q34) rfl
     have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q32) rfl
     have q156 := @Cash.Proof.mulL ℝ _ q69 q63 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q86 q33 q98 q154 q155 (@Cash.Proof.aj ℝ q4 q86 q33)
     have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q58) rfl
     have q158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q60) rfl
     have q159 := @Cash.Proof.mulL ℝ _ q59 q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q90 q91 q99 q157 q158 (@Cash.Proof.aj ℝ q4 q90 q91)
     have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q75) rfl
     have q161 := @Cash.Proof.mulL ℝ _ q64 q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q99 q100 q101 q159 q160 (@Cash.Proof.aj ℝ q4 q99 q100)
     have q162 := @Cash.Proof.mulL ℝ _ q70 q79 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q98 q101 q102 q156 q161 (@Cash.Proof.aj ℝ q4 q98 q101)
     have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q32) rfl
     have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q58) rfl
     have q167 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q60) rfl
     let q168 := Cash.Proof.leaf ⟨0, 1, 1⟩ q58
     let q169 := Cash.Proof.leaf ⟨1, 0, 1⟩ q60
     have q170 := Cash.Proof.mulL _ _ _ _ _ _ q166 q167 (@Cash.Proof.aj ℝ q4 q168 q169)
     have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q75) rfl
     have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q39) (@Eq.refl Bool true)
     let q173 := Cash.Proof.leaf ⟨1, 0, 1⟩ q75
     let q174 := Cash.Proof.leaf ⟨1, 0, 1⟩ q39
     have q175 := Cash.Proof.mulL _ _ _ _ _ _ q171 q172 (@Cash.Proof.aj ℝ q4 q173 q174)
     let q176 := Cash.Proof.node q168 q169
     let q177 := Cash.Proof.node q173 q174
     have q178 := Cash.Proof.mulL _ _ _ _ _ _ q170 q175 (@Cash.Proof.aj ℝ q4 q176 q177)
     have q179 := @Cash.Proof.aj ℝ q4 q129 (Cash.Proof.node q176 q177)
     have q181 := @Cash.Proof.cLeaf ℝ q4 q58 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q182 := @Cash.Proof.cLeaf ℝ q4 q60 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q183 := @Cash.Proof.both ℝ _ q120 q121 q168 q169 Cash.Proof.z Cash.Proof.z Cash.Proof.z q181 q182 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q184 := @Cash.Proof.cLeaf ℝ q4 q75 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q185 := @Cash.Proof.right0 ℝ _ q173 q174 q124 Cash.Proof.z q174 q184 (@Cash.Proof.azl ℝ q4 q174)
     have q186 := @Cash.Proof.both ℝ _ q123 q124 q176 q177 Cash.Proof.z q174 q174 q183 q185 (@Cash.Proof.azl ℝ q4 q174)
     have q187 := @Cash.Proof.aLeaf ℝ q4 q32 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     let q188 := Cash.Proof.node q128 q63
     have q189 := @Cash.Proof.left1 ℝ _ q128 q129 q129 q63 q188 q187 (@Cash.Proof.aj ℝ q4 q128 q63)
     have q190 := Cash.Proof.both _ _ _ _ _ _ _ q189 q186 (@Cash.Proof.aj ℝ q4 q188 q174)
     have q193 := fun (q1 : ¬Sensor.tent m x q2 = q3) => have q116 := (Or.resolve_right (Or.imp q82 q96 (Cash.Proof.neCases _ _ _ q1)) q115 :); have q132 := (Cash.Proof.hmul _ _ _ _ _ q116 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q130 q125 q131) :); have q164 := (fun (q153 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q70 q79)) => have q163 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q153 q162) q116 q113 :);
       (Cash.Proof.hfalse q163 :) :); have q180 := (Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp q148 q151 q152) q164) (Cash.Proof.mulL _ _ _ _ _ _ q165 q178 q179) :);
       have q191 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q132 q180 q190 :); have q192 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q41 q191 (@Cash.Proof.both ℝ _ _ _ q188 q174 _ _ _
       (@Cash.Proof.both ℝ _ q35 q33 q128 q63 _ _ _ (@Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true)) q107 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q192 :)
     exact Classical.byContradiction q193)
  apply le_trans _ fee
  have a := hg.indicator (Path.single _ r.ne).cell.isOpen.measurableSet
  have b := hg.indicator (Path.single _ l.ne).cell.isOpen.measurableSet
  rw [← integral_add a b]
  refine integral_mono (a.add b) hg (fun k => ?_)
  simp only [indicator,east_side,west_side]
  split_ifs <;> (first
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _ _ qi2 qi3
                    let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (WithLp.fst k)) q3
                    have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (peak m) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps))
                    have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (peak m)) q4 q5
                    have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 qi2
                    have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (peak m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (peak m)) q8
                    have q10 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (peak m) 1 Cash.Proof.eps))
                    have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (WithLp.fst k)) q9 q10
                    have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 qi3
                    have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q14 := Cash.Proof.both _ _ _ _ _ _ _ q13 q8 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                    have q15 := Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q7 q12 q14)
                    exact Classical.byContradiction (fun (q1 : ¬g k + g k ≤ g k) => q15))
                 | (set_option backward.isDefEq.respectTransparency false in
                    let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q3 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (g k) 1 Cash.Proof.eps))
                    have q4 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (g k)) (@Cash.Proof.normZero ℝ q2) q3
                    have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (g k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (g k)) q5
                    have q9 := fun (q1 : ¬g k + 0 ≤ g k) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q4 q6 q5) (Cash.Proof.negLE _ _ _ q1) :); have q8 := (Cash.Proof.hadd _ _ _ _ _ q7
                      (@Cash.Proof.hz ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z) :); (Cash.Proof.hfalse q8 :)
                    exact Classical.byContradiction q9)
                 | (set_option backward.isDefEq.respectTransparency false in
                    let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q3 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (g k) 1 Cash.Proof.eps))
                    have q4 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.normAtom ℝ q2 (g k)) q3
                    have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (g k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (g k)) q5
                    have q9 := fun (q1 : ¬0 + g k ≤ g k) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q4 q6 q5) (Cash.Proof.negLE _ _ _ q1) :); have q8 := (Cash.Proof.hadd _ _ _ _ _ q7
                      (@Cash.Proof.hz ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z) :); (Cash.Proof.hfalse q8 :)
                    exact Classical.byContradiction q9)
                 | (set_option backward.isDefEq.respectTransparency false in
                    let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                    have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (g k) 1 Cash.Proof.eps))
                    have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (g k)) q3 q4
                    have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (nn k)
                    have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                    have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (g k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (g k)) q8
                    have q10 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (g k) 1 Cash.Proof.eps))
                    have q13 := fun (q1 : ¬0 + 0 ≤ g k) => have q11 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q9 q10) (Cash.Proof.negLE _ _ _ q1) :);
                      (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q6 q11 q8) :)
                    exact Classical.byContradiction q13))

lemma install_sensor (I : Integral v) (h : Interior m x) (hr : W.c.Holds (S.core x) m.read)
    (known : W.Known m x F) :
    W.eng.cost (W.c + Config.sensor m) W.tape = W.eng.cost W.c W.tape := by
  apply le_antisymm _ (W.eng.mono W.good (Config.good_sensor.mpr h.size.le))
  have eq : slide m 0 = m := by ext <;> simp
  simpa [eq] using pay_slide I h hr known le_rfl (by rwa [eq])

lemma shift_sensor (I : Integral v) (mem : m ∈ W.c.sensors)
    (h : Interior m x) (hr : W.c.Holds (S.core x) m.read)
    (hd : 0 ≤ d) (h' : Interior (slide m d) x) :
    W.eng.cost (W.c + Config.sensor (slide m d)) W.tape ≤ W.eng.cost W.c W.tape +
      ↑(d * max 0 (Real.log ((slide m d).hi x / (slide m d).lo x))) :=
  pay_slide (F:=Classical.ofNonempty) I h hr (fun i _ _ => sensor I mem h hr _ i) hd h'

end World
end OAI.NumberTheory.RankCircuits.Virtual
