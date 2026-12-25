-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Activation.Criterion
public import OAI.NumberTheory.ShaFiniteness.Flags.ChamberLevel
public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
import OAI.Algebra.Order.MultiplicationBounds

/-!
Oppositely marked pair
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Chi
open OAI.NumberTheory.HeckeWeil.AR Activation MeasureTheory ProbabilityTheory Set

variable {X Y : Type 1} [Flags X] [Flags Y]

def Normal (u : Param) (x : X) : Prop :=
  ∃ v : NNReal, 1 ≤ (v : ℝ) ∧ (v : ℝ) ≤ u.L ^ (0.001:ℝ) ∧
    displ 0 x = ENNReal.ofReal (rate X) • gaussianReal 0 v

variable {u : Param} {x y : X}

lemma Normal.through (hx : Normal u x) {c : ℝ} {r : Obj X → Obj Y} (hr : Grade c r) :
    Normal u (push r x : Y) := by
  obtain ⟨v,h,k,law⟩ := hx
  exact ⟨v, h, k, by rw [hr.marginal_push, law, hr.rate_eq, ENNReal.ofReal_mul hr.nonneg,
    mul_smul]⟩

lemma Normal.nobump (hx : Normal u x) (t : ℝ) : displ 0 x {t} = 0 := by
  obtain ⟨v,h,k,law⟩ := hx
  have hv : v ≠ 0 := by exact_mod_cast ne_of_gt (zero_lt_one.trans_le h)
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  simp [law]

set_option maxHeartbeats 4000000 in
lemma Normal.tail [FlagTheory.{1}] (hx : Normal u x) :
    dist x (clip x (-scope u) (scope u)) ^ 2 ≤ rate X / u.L ^ (0.5:ℝ) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q3 := @IsScalarTower.right ENNReal ENNReal ENNReal.instCommSemiring ENNReal.instCommSemiring.toSemiring (Algebra.id ENNReal)
   have q42 := HeckeWeil.Money.payLeaf 2560000000 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1) :)
   have q43 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) :) _ q42
   have q44 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X)) :) _ q43
   have q48 := HeckeWeil.Money.payLeaf 2560000000 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ :)
   have q49 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) :) _ q48
   have q50 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X)) :) _ q49
   have q55 := HeckeWeil.Money.payLeaf 0 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) :)
   have q56 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) :) _ q55
   have q62 := HeckeWeil.Money.payLeaf 2560000000 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6) :)
   have q63 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) :) _ q62
   have q69 := HeckeWeil.Money.payLeaf 0 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ :)
   have q94 := HeckeWeil.Money.payLeaf 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 2457600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q95 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q94
   have q96 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) _ q95
   have q100 := HeckeWeil.Money.payLeaf 245760000 245760000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q101 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q100
   have q102 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1) _ q101
   have q103 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) _ q102
   have q108 := HeckeWeil.Money.payLeaf 245760000 245760000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q108
   have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t))) _ q109
   have q111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q110
   have q115 := HeckeWeil.Money.payLeaf 491520000 4628480000 (Real.log 1)
   have q116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u))))) _ q115
   have q117 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1536000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0))) _ q116
   have q118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q117
   have q123 := HeckeWeil.Money.payLeaf 0 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
   have q129 := HeckeWeil.Money.payLeaf 2560000000 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
   have q130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q129
   have q131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t))) _ q130
   have q132 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q131
   have q136 := HeckeWeil.Money.payLeaf 2560000000 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
   have q137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ q136
   have q138 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q137
   have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 5120000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q138
   have q143 := HeckeWeil.Money.payLeaf 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000 15360000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q144 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q143
   have q145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1) _ q144
   have q146 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 491520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) _ q145
   have q150 := HeckeWeil.Money.payLeaf 491520000 2560000000 (Real.log 1)
   have q151 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u))))) _ q150
   have q152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1536000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0))) _ q151
   have q153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q152
   have q157 := HeckeWeil.Money.payLeaf 2560000000 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))
   have q158 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ q157
   have q159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q158
   have q160 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q159
   have q164 := HeckeWeil.Money.payLeaf 7680000000 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q164
   have q166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ q165
   have q167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q166
   have q171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q158
   have q172 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q171
   have q175 := HeckeWeil.Money.payLeaf 10240000000 5120000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q176 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q175
   have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ q176
   have q178 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q177
   have q182 := HeckeWeil.Money.payLeaf 3051520000 2560000000 (Real.log 1)
   have q183 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u))))) _ q182
   have q184 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1536000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0))) _ q183
   have q185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q184
   have q190 := HeckeWeil.Money.payLeaf 15114240000 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q191 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q190
   have q192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ q191
   have q193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q192
   have q197 := HeckeWeil.Money.payLeaf 0 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q198 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 15360000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q197
   have q199 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ q198
   have q200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q199
   have q203 := HeckeWeil.Money.payLeaf 245760000 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q204 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1536000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))))) _ q203
   have q205 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5611520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u))))) _ q204
   have q206 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q205
   have q210 := HeckeWeil.Money.payLeaf 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q211 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q210
   have q212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1) _ q211
   have q213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) _ q212
   have q217 := HeckeWeil.Money.payLeaf 5365760000 245760000 (Real.log 1)
   have q218 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u))))) _ q217
   have q219 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1536000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0))) _ q218
   have q220 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q219
   have q223 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q197
   have q224 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ q223
   have q225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q224
   have q266 := HeckeWeil.Money.payLeaf 2560000000 2560000000 (Real.log (rate X))
   have q267 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) :) _ q266
   have q268 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) :) _ q267
   have q273 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) :) _ q42
   have q274 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X)) :) _ q273
   have q279 := HeckeWeil.Money.payLeaf 1536000000 1280000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))))
   have q280 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q279
   have q281 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u))))) _ q280
   have q282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q281
   have q287 := HeckeWeil.Money.payLeaf 1280000000 1536000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))))
   have q288 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q287
   have q289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u))))) _ q288
   have q290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q289
   have q297 := HeckeWeil.Money.payLeaf 0 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999) :)
   have q298 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q297
   have q304 := HeckeWeil.Money.payLeaf 1280000000 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))))
   have q305 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q304
   have q306 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u))))) _ q305
   have q307 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q306
   have q312 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))))) _ q203
   have q313 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u))))) _ q312
   have q314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q313
   have q317 := HeckeWeil.Money.payLeaf 0 245760000 (Real.log (Real.log (Nat.cast (Param.r u))))
   have q318 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5365760000 (Real.log 1)) _ q317
   have q319 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0))) _ q318
   have q320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q319
   have q323 := HeckeWeil.Money.payLeaf 1290240000 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))))
   have q324 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q323
   have q325 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u))))) _ q324
   have q326 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q325
   have q335 := fun (q329 : (0 < (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9 :)) (q330 : 0 < HeckeWeil.Money.NormLemma.qp 0 9)
     (q331 : 0 ≤ HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) => have q334 := (fun (q332 : HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)) ≤ 0) => HeckeWeil.Money.absurdLe _ _
     (HeckeWeil.Money.DB.rpZeroPos _ _ q330 q331 q332) q329 :); (HeckeWeil.Money.refuteLe _ _ q334 :)
   have q338 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) :) _ q48
   have q339 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X)) :) _ q338
   have q343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) :) _ q267
   have q347 := HeckeWeil.Money.payLeaf 2560000000 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X) :)
   have q348 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) _ q347
   have q349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) :) _ q348
   have q357 := HeckeWeil.Money.payLeaf 0 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) :) _ q357
   have q363 := HeckeWeil.Money.payLeaf 0 245760000 (Real.log (Nat.cast u.t))
   have q364 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t))) _ q363
   have q365 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q364
   have q366 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q365
   have q369 := HeckeWeil.Money.payLeaf 245760000 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t))
   have q370 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t))) _ q369
   have q371 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q370
   have q372 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q371
   have q379 := HeckeWeil.Money.payLeaf 0 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1
   have q380 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q379
   have q381 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) _ q380
   have q385 := HeckeWeil.Money.payLeaf 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654197665240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q386 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q385
   have q387 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q386
   have q388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) _ q387
   have q392 := HeckeWeil.Money.payLeaf 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654247550170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q393 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q392
   have q394 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q393
   have q395 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) _ q394
   have q399 := HeckeWeil.Money.payLeaf 0 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1
   have q400 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q399
   have q401 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) _ q400
   have q406 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 491520000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t))) _ q109
   have q407 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q406
   have q410 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 491520000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t))) _ q363
   have q411 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q410
   have q412 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q411
   have q415 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q297
   have q428 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t))) _ q369
   have q429 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q428
   have q430 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q429
   have q433 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1536000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0))) _ q318
   have q434 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q433
   have q438 := HeckeWeil.Money.payLeaf 5120000000 245760000 (Real.log 1)
   have q439 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u))))) _ q438
   have q440 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1536000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0))) _ q439
   have q441 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q440
   have q444 := HeckeWeil.Money.payLeaf 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q445 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q444
   have q446 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1) _ q445
   have q447 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) _ q446
   have q451 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) :) _ q357
   have q457 := HeckeWeil.Money.payLeaf 7680000000 7434240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q458 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q457
   have q459 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ q458
   have q460 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q459
   have q464 := HeckeWeil.Money.payLeaf 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213516760000 34524930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q465 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q464
   have q466 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1) _ q465
   have q467 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) _ q466
   have q483 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale (nat_lit 100) (Real.log (Nat.cast (Param.r u))) + HeckeWeil.Money.scale (nat_lit 0) (HeckeWeil.Money.NormLemma.qp (nat_lit 99) (nat_lit 0) * Real.log (Nat.cast
     (Param.r u))) + (HeckeWeil.Money.scale (nat_lit 100) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp
     (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))))) (HeckeWeil.Money.scale (nat_lit 100) (Real.log (Nat.cast (Param.r u))) + HeckeWeil.Money.scale (nat_lit 1) (HeckeWeil.Money.NormLemma.qp (nat_lit 99) (nat_lit 0) * Real.log (Nat.cast
     (Param.r u))) + (HeckeWeil.Money.scale (nat_lit 100) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp
     (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))))) (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
   have q484 := HeckeWeil.Money.payScale 1 100 (HeckeWeil.Money.scale (nat_lit 100) (Real.log (Nat.cast (Param.r u))) + HeckeWeil.Money.scale (nat_lit 0) (HeckeWeil.Money.NormLemma.qp (nat_lit 99) (nat_lit 0) * Real.log (Nat.cast
     (Param.r u))) + (HeckeWeil.Money.scale (nat_lit 100) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp
     (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))))) (HeckeWeil.Money.scale (nat_lit 200) (Real.log (Nat.cast (Param.r u))) + HeckeWeil.Money.scale (nat_lit 0) (HeckeWeil.Money.NormLemma.qp (nat_lit 99) (nat_lit 0) * Real.log (Nat.cast
     (Param.r u))) + (HeckeWeil.Money.scale (nat_lit 100) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp
     (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))))) (Real.log (Nat.cast (Param.r u))) (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 100 100 _)))
   have q486 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
   have q487 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) _ q486
   have q488 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 (Real.log (Nat.cast (Param.r u))) + HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) _ q487
   have q489 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)
   have q490 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ q489
   have q491 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 (Real.log (Nat.cast (Param.r u))) + HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) _ q490
   have q493 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 200) (Real.log (Nat.cast (Param.r u))) + HeckeWeil.Money.scale (nat_lit 0) (HeckeWeil.Money.NormLemma.qp (nat_lit 99) (nat_lit 0) * Real.log (Nat.cast
     (Param.r u))) + (HeckeWeil.Money.scale (nat_lit 200) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 0) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp
     (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))))
   have q494 := HeckeWeil.Money.payLeaf 0 1 (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))
   have q495 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 (Real.log (Nat.cast (Param.r u)))) _ q494
   have q496 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 200) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 0) (Real.log (HPow.hPow (β := ℝ)
     (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ q495
   have q497 := HeckeWeil.Money.payLeaf 100 100 (Real.log (Nat.cast (Param.r u)))
   have q498 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) _ q497
   have q499 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 100) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 0) (Real.log (HPow.hPow (β := ℝ)
     (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ q498
   have q500 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 (Real.log (Nat.cast (Param.r u))) + HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) _ q487
   have q505 := fun (q478 : HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) = HeckeWeil.Money.scale 100 (Real.log (Nat.cast (Param.r u)))) (q479 : Real.log (HPow.hPow (β := ℝ)
     (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)) = Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) (q480 : 0 < HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))
     (q481 : Real.log (Nat.cast (Param.r u)) ≤ Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))) => have q485 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q483 q484
     (@HeckeWeil.Money.weakenEq _ _ q478) :); have q492 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q488 q491 (HeckeWeil.Money.weakenEq _ _ q479) :); have q504 := (fun (q482 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t ≤ 0) =>
     have q501 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ _ _ _ q490) (@HeckeWeil.Money.payZero 100 _) q482) (HeckeWeil.Money.payLe _ _ _ _ _ _ q499 q500 q481) :);
     have q502 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q493 q496 q480) q501 :); have q503 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q485 q492) q502 :); (HeckeWeil.Money.crash _ q503 :) :);
     (HeckeWeil.Money.refuteLe _ _ q504 :)
   have q506 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q512 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q516 := fun (q507 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q508 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q510 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q507 :); have q511 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q508 :); have q515 := (fun (q509 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q513 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q512 q509 :); have q514 := (HeckeWeil.Money.stepTT _ _ _ q510 (HeckeWeil.Money.stepTT _ _ _ q511 q513) :);
     (HeckeWeil.Money.crash _ q514 :) :); (HeckeWeil.Money.refuteLt _ _ q515 :)
   have q517 := HeckeWeil.Money.protectCut _ q516 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q518 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q506 2) HeckeWeil.Money.DB.onePos q517
   have q522 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)
   have q523 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ q522
   have q524 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast (Param.r u)))) _ q523
   have q525 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
   have q526 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) _ q525
   have q527 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast (Param.r u)))) _ q526
   have q532 := fun (q519 : Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)) = Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) (q520 : Real.log (HPow.hPow
     (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)) ≤ Real.log (Nat.cast (Param.r u))) => have q528 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q524 q527 (HeckeWeil.Money.flipEq _ _ q519) :); have q531 := (fun
     (q521 : Real.log (Nat.cast (Param.r u)) < Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t) => have q529 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ _ _ q527 (@HeckeWeil.Money.payLeft 1 _ _ _ _
     (@HeckeWeil.Money.payLeaf 1 1 _)) q520) (@HeckeWeil.Money.payLt 0 _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)) q524 q521) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q528 q529) :) :);
     (HeckeWeil.Money.refuteLt _ _ q531 :)
   have q533 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q534 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q535 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q536 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
   have q537 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
   have q538 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q537
   have q539 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q538
   have q540 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q536 q539) (Param.r_eq u)
   have q541 := HeckeWeil.Money.DB.logPosLe _ _ q535 (HeckeWeil.Money.flipEq _ _ q540)
   have q542 := HeckeWeil.Money.protectCut _ q532 (HeckeWeil.Money.DB.rpLog _ _ _ q533 q534) q541
   have q547 := HeckeWeil.Money.DB.scaleSame 99 0 (Real.log (Nat.cast (Param.r u)))
   have q550 := fun (q545 : HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)) ≤ 0) => have q549 := (fun (q546 : 0 < Real.log (Nat.cast (Param.r u))) => HeckeWeil.Money.absurdLt _ _
     (HeckeWeil.Money.DB.Same.pos q547 q546) q545 :); (HeckeWeil.Money.refuteLt _ _ q549 :)
   have q553 := fun (q543 : 0 < Real.log (Nat.cast (Param.r u))) => have q552 := (fun (q544 : HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)) ≤ 0) => HeckeWeil.Money.badPair _ _ q543
     (HeckeWeil.Money.protectCut _ q550 q544) :); (HeckeWeil.Money.refuteLe _ _ q552 :)
   have q554 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)
   have q555 := HeckeWeil.Money.Bridge.right (Real.log (Nat.cast (Param.r u)))
   have q556 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q557 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q558 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q557
   have q559 := HeckeWeil.Money.NormLemma.tr _ _ _ q558 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q560 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q559
   have q561 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q560) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
   have q562 := HeckeWeil.Money.Translate.yes _ _ q561 (Param.t_big u)
   have q563 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q562
   have q564 := HeckeWeil.Money.DB.mulPP _ _ (@HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q506 2) HeckeWeil.Money.DB.onePos q517) q563
   have q565 := HeckeWeil.Money.Bridge.pay _ _ _ q554 _ _ _ q555 q564 q542
   have q566 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 9) (HeckeWeil.Money.protectCut _ q553 q565)
   have q578 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q553 q565)
   have q579 := HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 1) q578
   have q580 := HeckeWeil.Money.DB.Same.nn (@HeckeWeil.Money.DB.invSame _) q579
   have q581 := HeckeWeil.Money.DB.mulNN _ _ q580 (@rate_nonneg X qi1.toWBTCone.toAxis)
   have q582 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
   have q583 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
   have q584 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have q585 := HeckeWeil.Money.NormLemma.tr _ _ _ q582 (HeckeWeil.Money.NormLemma.tr _ _ _ q583 q584)
   have q586 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q585
   have q587 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q586
   have q588 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999 0)
   have q589 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 6) (HeckeWeil.Money.NormLemma.tr _ _ _ q587 q588)
   have q595 := HeckeWeil.Money.NormLemma.rr (Real.log (Nat.cast (Param.r u)))
   have q596 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q595 (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q597 := HeckeWeil.Money.NormLemma.ticomm (Real.log (Nat.cast (Param.r u))) (HeckeWeil.Money.NormLemma.qp 99 0)
   have q598 := (by norm_num : (@Eq ℝ (Nat.cast 1 / 10 ^ 1) (Nat.cast 1 * (10 ^ 1)⁻¹) :))
   have q599 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q600 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q601 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q602 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q600 q601
   have q603 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q599 q602)
   have q604 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q603) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q605 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q604
   have q606 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
   have q607 := HeckeWeil.Money.NormLemma.tr _ _ _ q598 (HeckeWeil.Money.NormLemma.tr _ _ _ q605 q606)
   have q608 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q607
   have q609 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q596 q597) q608
   have q610 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q609 (HeckeWeil.Money.NormLemma.qp_nat 5)
   have q611 := HeckeWeil.Money.NormLemma.tr _ _ _ q610 (@HeckeWeil.Money.NormLemma.rpnat _ 5)
   have q612 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (Real.log (Nat.cast (Param.r u)) * 100) 0.1) (Nat.cast 6)) _ (HeckeWeil.Money.Translate.rpowN (scope u) 6) q611
   have q619 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 999999 0)
   have q623 := (by norm_num : (@Eq ℝ (Nat.cast 5 / 10 ^ 1) (Nat.cast 5 * (10 ^ 1)⁻¹) :))
   have q624 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 4) q604
   have q625 := HeckeWeil.Money.NormLemma.tr _ _ _ q624 (HeckeWeil.Money.NormLemma.qp_mul 4 0 0 9 0 1 rfl)
   have q626 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 5 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q623 q625)
   have q627 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q596 q597) q626
   have q628 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (rate X)) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q627)
   have q629 := HeckeWeil.Money.NormLemma.tr _ _ _ q628 (@HeckeWeil.Money.NormLemma.ticomm _ _)
   have q630 := HeckeWeil.Money.Translate.rdiv (rate X) (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) 0.5)
   have q631 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ (rate X) (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (Real.log (Nat.cast (Param.r u)) * 100) 0.5))) _ q630 q629
   have q643 := HeckeWeil.Money.stepTL _ _ _ q535 (HeckeWeil.Money.flipEq _ _ q540)
   have q644 := HeckeWeil.Money.DB.logPosLe _ _ q643 (HeckeWeil.Money.weakenEq _ _ q540)
   have q646 := (by norm_num : (@Eq ℝ (Nat.cast 1 / 10 ^ 3) (Nat.cast 1 * (10 ^ 3)⁻¹) :))
   have q647 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 2)
   have q648 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 2
   have q649 := HeckeWeil.Money.NormLemma.tr _ _ _ q648 (HeckeWeil.Money.NormLemma.qp_pow 9 0 3 999 0 rfl)
   have q650 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 3) (HeckeWeil.Money.NormLemma.tr _ _ _ q647 q649)
   have q651 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q650) (HeckeWeil.Money.NormLemma.qp_inv 999 0)
   have q652 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q651
   have q653 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 999)
   have q654 := HeckeWeil.Money.NormLemma.tr _ _ _ q646 (HeckeWeil.Money.NormLemma.tr _ _ _ q652 q653)
   have q655 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 3) q654
   have q656 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q596 q597) q655
   have q659 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q660 := HeckeWeil.Money.LogConst.splitLog 15624 624 1 24 rfl
   have q661 := HeckeWeil.Money.LogConst.splitLog 999999 15624 1 63 rfl
   have q662 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q663 := HeckeWeil.Money.DB.mulScale 99 0 (Real.log (Nat.cast (Param.r u)))
   have q670 := fun (q1 : NNReal) (q2 : @And (1 ≤ NNReal.toReal q1) (@And (@LE.le ℝ _ (NNReal.toReal q1) (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) 0.001)) (displ 0 x = ENNReal.ofReal (rate X) • gaussianReal 0 q1))) =>
     have q45 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000
     (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))) :) _ q44 :); have q46 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q45 :); have q47 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q46 :);
     have q51 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000
     (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))) :) _ q50 :); have q52 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q51 :); have q53 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q52 :);
     have q57 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)) :) _ q56 :); have q58 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) :) _ q57 :); have q59 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q58 :); have q60 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q59 :);
     have q61 := (HeckeWeil.Money.payScale 2560000000 6 (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) :) q60 :); have q64 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log
     (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)) :) _ q63 :);
     have q65 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) :) _ q64 :); have q66 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q65 :); have q67 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q66 :);
     have q70 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)) :) _ q69 :); have q71 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) :) _ q70 :); have q72 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) :) _ q71 :); have q73 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q72 :); have q74 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q73 :);
     have q75 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4)) :) _ q63 :); have q76 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) :) _ q75 :); have q77 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q76 :); have q78 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q77 :);
     have q81 := (HeckeWeil.Money.payLeaf 0 2560000000 (Real.log (NNReal.toReal q1 ^ 4) :) :); have q82 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) :) _ q81 :); have q83 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) :) _ q82 :);
     have q84 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) :) _ q83 :); have q85 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q84 :); have q86 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q85 :);
     have q87 := (HeckeWeil.Money.payLeaf 10240000000 10240000000 (Real.log (NNReal.toReal q1)) :); have q88 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X))) :) _ q87 :); have q89 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) :) _ q88 :); have q90 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q89 :);
     have q91 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q90 :); have q92 := (HeckeWeil.Money.payScale 2560000000 4
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (NNReal.toReal q1)) q91 :); have q97 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q96 :); have q98 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q97 :);
     have q99 := (HeckeWeil.Money.payScale 245760000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) 1 q98 :);
     have q104 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q103 :); have q105 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q104 :);
     have q106 := (HeckeWeil.Money.payScale 245760000 1 (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 491520000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q105 :); have q112 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q111 :);
     have q113 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q112 :); have q119 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q118 :); have q120 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q119 :);
     have q124 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) :) _ q123 :); have q125 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) :) _ q124 :);
     have q126 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) :) _ q125 :); have q127 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q126 :);
     have q128 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 491520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q127 :); have q133 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q132 :);
     have q134 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 491520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q133 :); have q135 := (HeckeWeil.Money.payScale 2560000000 1
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 491520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 491520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0)) q134 :); have q140 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q139 :);
     have q141 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 491520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q140 :); have q147 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q146 :); have q148 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q147 :);
     have q149 := (HeckeWeil.Money.payScale 2560000000 6 (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 491520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 491520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q148 :); have q154 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q153 :); have q155 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q154 :);
     have q161 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q160 :); have q162 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 3051520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q161 :); have q163 := (HeckeWeil.Money.payScale 2560000000 1
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 3051520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 3051520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) q162 :); have q168 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q167 :);
     have q169 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 3051520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q168 :); have q173 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q172 :);
     have q174 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 3051520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q173 :); have q179 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q178 :);
     have q180 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 3051520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q179 :); have q181 := (HeckeWeil.Money.payScale 2560000000 2
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 3051520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 3051520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15360000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) q180 :); have q186 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q185 :); have q187 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15360000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q186 :);
     have q194 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q193 :); have q195 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5611520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q194 :); have q196 := (HeckeWeil.Money.payScale 245760000 1
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5611520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5611520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15360000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) q195 :); have q201 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q200 :);
     have q202 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5611520000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q201 :); have q207 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q206 :); have q208 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q207 :);
     have q214 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q213 :); have q215 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q214 :);
     have q216 := (HeckeWeil.Money.payScale 245760000 2 (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654263401690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q215 :); have q221 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q220 :); have q222 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q221 :);
     have q226 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q225 :); have q227 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q226 :); have q229 := (HeckeWeil.Money.payLeaf 0 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X))) :) :); have q230 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q229 :);
     have q231 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) :) _ q230 :); have q232 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) :) _ q231 :); have q233 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q232 :);
     have q234 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q233 :); have q235 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) :) _ q123 :); have q236 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) :) _ q235 :);
     have q237 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) :) _ q236 :); have q238 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q237 :);
     have q239 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q238 :); have q240 := (HeckeWeil.Money.payLeaf 2560000000 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)) :) :); have q241 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) :) _ q240 :);
     have q242 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1))) _ q241 :); have q243 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) :) _ q242 :); have q244 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q243 :);
     have q245 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 0 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0
     (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q244 :); have q247 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (NNReal.toReal q1 ^ 4)) :) _ q69 :); have q248 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) :) _ q247 :); have q249 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) :) _ q248 :); have q250 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q249 :); have q251 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q250 :);
     have q252 := (HeckeWeil.Money.payLeaf 2560000000 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X) :) :); have q253 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X))) :) _ q252 :); have q254 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1))) _ q253 :); have q255 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) :) _ q254 :); have q256 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q255 :);
     have q257 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 0 (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q256 :); have q261 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log
     (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) :) _ q81 :); have q262 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) :) _ q261 :); have q263 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) :) _ q262 :); have q264 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q263 :); have q265 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q264 :);
     have q269 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))) :) _ q268 :); have q270 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q269 :); have q271 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q270 :);
     have q275 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))) :) _ q274 :); have q276 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q275 :); have q277 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q276 :);
     have q278 := (HeckeWeil.Money.payScale 1280000000 2 (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 5120000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1) :) q277 :); have q283 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q282 :); have q284 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q283 :);
     have q285 := (HeckeWeil.Money.payScale 1280000000 1 (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 2816000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) q284 :); have q291 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q290 :); have q292 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q291 :);
     have q293 := (HeckeWeil.Money.payScale 1536000000 1 (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1280000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 2816000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) q292 :); have q294 := (HeckeWeil.Money.payScale 1536000000 10
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1280000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1280000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) :) (@HeckeWeil.Money.payLeft 15360000000 _ _ _ _ (@HeckeWeil.Money.payRight 15360000000 _ _ _ _
     (@HeckeWeil.Money.payRight 15360000000 _ _ _ _ q57))) :); have q299 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) :) _ q298 :);
     have q300 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) :) _ q299 :); have q301 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q300 :);
     have q302 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1280000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q301 :); have q303 := (HeckeWeil.Money.payScale 10240000 1000
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1280000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1280000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999) :) q302 :); have q308 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q307 :); have q309 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q308 :);
     have q310 := (HeckeWeil.Money.payScale 10240000 1 (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1280000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1290240000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 491520000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) q309 :); have q315 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q314 :); have q316 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q315 :);
     have q321 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q320 :); have q322 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q321 :);
     have q327 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 5120000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 5120000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q326 :); have q328 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q327 :);
     have q340 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000
     (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))) :) _ q339 :); have q341 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q340 :); have q342 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q341 :);
     have q344 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000
     (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))) :) _ q343 :); have q345 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q344 :); have q346 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q345 :);
     have q350 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000
     (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))) :) _ q349 :); have q351 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q350 :); have q352 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q351 :);
     have q359 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) :) _ q358 :);
     have q360 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) :) _ q359 :); have q361 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q360 :);
     have q362 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q361 :); have q367 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q366 :);
     have q368 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q367 :); have q373 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q372 :);
     have q374 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q373 :); have q382 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q381 :); have q383 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 491520000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q382 :);
     have q384 := (HeckeWeil.Money.payScale 2457599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999965419766524 6931 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 491520000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17033625599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 491520000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) 1 q383 :);
     have q389 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q388 :); have q390 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 491520000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q389 :);
     have q391 := (HeckeWeil.Money.payScale 2457599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999965419766524 10000 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654262910170000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 491520000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 49151999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999308460575410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 491520000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q390 :); have q396 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q395 :); have q397 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 491520000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q396 :);
     have q398 := (HeckeWeil.Money.payScale 2457599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999965424755017 10000 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 491520000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 49151999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999308460575410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 491520000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q397 :); have q402 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q401 :); have q403 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 491520000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q402 :);
     have q404 := (HeckeWeil.Money.payScale 2457599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999965424755017 6932 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 491520000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 491520000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 491520000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) 1 q403 :);
     have q408 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q407 :); have q409 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q408 :); have q413 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 0 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q412 :);
     have q414 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q413 :); have q416 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) :) _ q415 :); have q417 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log
     (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) :) _ q416 :); have q418 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 491520000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q417 :);
     have q419 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 5120000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q418 :); have q422 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q229 :); have q423 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) :) _ q422 :); have q424 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000000
     (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) :) _ q423 :); have q425 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 491520000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q424 :);
     have q426 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q425 :); have q431 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q430 :);
     have q432 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5365760000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q431 :); have q435 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q434 :); have q436 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q435 :);
     have q442 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q441 :); have q443 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q442 :);
     have q448 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q447 :); have q449 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q448 :);
     have q450 := (HeckeWeil.Money.payScale 245760000 2 (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213025240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213516760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q449 :); have q452 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) :) _ q451 :);
     have q453 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) :) _ q452 :); have q454 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q453 :);
     have q455 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213516760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q454 :); have q461 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) :) _ q460 :);
     have q462 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213516760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) :) _ q461 :); have q463 := (HeckeWeil.Money.payScale 1815000 4096
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213516760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213516760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 15114240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) q462 :); have q468 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4)))) :) _ q467 :); have q469 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log
     (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) :) _ q468 :);
     have q470 := (HeckeWeil.Money.payScale 1815000 19022 (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654213516760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :)
     (HeckeWeil.Money.scale 17036083199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999760324401777844 1 + (HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999654248041690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000000 (Real.log 1) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log (Nat.cast (Param.r u)))) + (HeckeWeil.Money.scale 1536000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u)))) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + (HeckeWeil.Money.scale 2560000000 (Real.log
     ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 2560000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log (rate X))) + (HeckeWeil.Money.scale 15360000000 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)) + (HeckeWeil.Money.scale 2560000000 (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹) + HeckeWeil.Money.scale 2560000000 (Real.log (NNReal.toReal q1 ^ 4))))) + (HeckeWeil.Money.scale 10240000000 (Real.log (NNReal.toReal q1)) + (HeckeWeil.Money.scale 2560000000
     (Real.log (NNReal.toReal q1 ^ 4 * rate X)) + HeckeWeil.Money.scale 2560000000 (Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)))) + HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 10240000000
     (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999)) + HeckeWeil.Money.scale 245760000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) + HeckeWeil.Money.scale 245760000 (Real.log
     (Nat.cast u.t)) + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 2560000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 2560000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 7680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) :) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q469 :); have q477 := (fun (q10 : HeckeWeil.Money.scale (nat_lit 1) (HeckeWeil.Money.NormLemma.qp (nat_lit 99) (nat_lit 0) * Real.log (Nat.cast (Param.r u))) = HeckeWeil.Money.scale (nat_lit 100)
     (Real.log (Nat.cast (Param.r u))) → Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)) = Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t → OfNat.ofNat
     (nat_lit 0) < HeckeWeil.Money.NormLemma.qp (nat_lit 99) (nat_lit 0) * Real.log (Nat.cast (Param.r u)) → Real.log (Nat.cast (Param.r u)) ≤ Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0))
     (Nat.cast u.t)) → OfNat.ofNat (nat_lit 0) < Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) (q11 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) (q12 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t ≤ Real.log (Nat.cast (Param.r u))) (q13 : (0 < (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9 :)) (q14 : (Real.log (NNReal.toReal q1 ^ 4 * rate X) = Real.log (NNReal.toReal q1 ^ 4) + Real.log (rate X) :)) (q15 : 0 < rate X) (q16 : (Real.log
     ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)) = Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ + Real.log (NNReal.toReal q1 ^ 4 * rate X) :)) (q17 : (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X))) = Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) + Real.log ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)) :)) (q18 : Real.log (Nat.cast (Param.r u)) ≤ Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0))
     (Nat.cast u.t))) (q19 : Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)) = Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) (q20 : (Real.log
     (NNReal.toReal q1) ≤ Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 999) :)) (q21 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ Real.log (Nat.cast u.t)) (q22 : HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q23 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q24 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q25 : Real.log (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q26 : Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (q27 : Real.log (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
     (q28 : Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) (q29 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q30 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q31 : Real.log 1 = 0)
     (q32 : (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ * rate X < HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)) :)) (q33 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q34 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q35 : (Real.log (NNReal.toReal q1 ^ 4) = HeckeWeil.Money.scale 4 (Real.log (NNReal.toReal q1)) :)) (q36 : (Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ = -Real.log (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6) :)) (q37 : (Real.log
     (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6) = HeckeWeil.Money.scale 6 (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9)) :)) (q38 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q39 : (Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1)⁻¹ = -Real.log ((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 1) :)) (q40 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) = HeckeWeil.Money.scale 100 (Real.log (Nat.cast (Param.r u)))) => have q54 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q47) q53
     (@HeckeWeil.Money.flipEq _ _ q39) :); have q68 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q61 q67 (@HeckeWeil.Money.flipEq _ _ q37) :); have q79 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q74 (HeckeWeil.Money.payNeg _ _ _ _ q78)
     (@HeckeWeil.Money.weakenEq _ _ q36) :); have q80 := (HeckeWeil.Money.stepLL _ _ _ q54 (HeckeWeil.Money.stepLL _ _ _ q68 q79) :); have q93 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q86 q92 (HeckeWeil.Money.weakenEq _ _ q35) :);
     have q107 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q99 q106 (@HeckeWeil.Money.flipEq _ _ q34) :); have q114 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q105 q113 (@HeckeWeil.Money.flipEq _ _ q33) :);
     have q121 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q120 (@HeckeWeil.Money.payZero 4628480000 _) (HeckeWeil.Money.weakenEq _ _ q31) :); have q122 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q93 q107)
     (HeckeWeil.Money.stepLL _ _ _ q114 q121) :); have q142 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q128 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q135 q141) (@HeckeWeil.Money.weakenEq _ _ q28) :);
     have q156 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q141 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q149 q155) (@HeckeWeil.Money.weakenEq _ _ q27) :); have q170 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 2560000000 _ _ _ _ q133) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q163 q169) (@HeckeWeil.Money.weakenEq _ _ q26) :); have q188 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q174
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q181 q187) (@HeckeWeil.Money.weakenEq _ _ q25) :); have q189 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q142 q156) (HeckeWeil.Money.stepLL _ _ _ q170 q188) :);
     have q209 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q196 q202) q208 (@HeckeWeil.Money.flipEq _ _ q24) :); have q228 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q216 q222) q227 (@HeckeWeil.Money.flipEq _ _ q23) :); have q246 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q234 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q239 q245) (@HeckeWeil.Money.weakenEq _ _ q17) :);
     have q258 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q245 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q251 q257) (@HeckeWeil.Money.weakenEq _ _ q16) :); have q259 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q209 q228)
     (HeckeWeil.Money.stepLL _ _ _ q246 q258) :); have q260 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q80 q122) (HeckeWeil.Money.stepLL _ _ _ q189 q259) :); have q272 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q257
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q265 q271) (@HeckeWeil.Money.weakenEq _ _ q14) :); have q405 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q384 q391 q30) (HeckeWeil.Money.payLt _ _ _ _ _ _ q398 q404 q29) :);
     have q420 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10240000000 _ _ _ _ (@HeckeWeil.Money.payLeft 10240000000 _ _ _ _ (@HeckeWeil.Money.payLeft 10240000000 _ _ _ _ q88))) q419 q20 :);
     have q421 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q409 q414 q21) q420 :); have q456 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q443 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q450 q455) q11 :);
     have q471 := (HeckeWeil.Money.stepLL _ _ _ q456 (HeckeWeil.Money.payLe _ _ _ _ _ _ q463 q470 q22) :); have q476 := (fun (q41 : 0 ≤ HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) =>
     have q286 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q278 q285 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ _ 0 1 q41)) :); have q295 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q293 q294 (@HeckeWeil.Money.flipEq _ _
     (@HeckeWeil.Money.DB.rpQ _ 0 9 q41)) :); have q296 := (HeckeWeil.Money.stepLL _ _ _ q272 (HeckeWeil.Money.stepLL _ _ _ q286 q295) :); have q311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q303 q310 (@HeckeWeil.Money.weakenEq _ _
     (@HeckeWeil.Money.DB.rpQ _ 0 999 q41)) :); have q336 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q335 q13 q38 q41) :); have q337 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q316 q322) q328 (HeckeWeil.Money.flipEq _ _ q336) :); have q353 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 1) (HeckeWeil.Money.protectCut _ q335 q13 q38 q41) :);
     have q354 := (HeckeWeil.Money.DB.Same.pos (@HeckeWeil.Money.DB.invSame _) q353 :); have q355 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q354 q15) :); have q356 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q342 q346) q352 (HeckeWeil.Money.flipEq _ _ q355) :); have q375 := (q10 q40 q19 (HeckeWeil.Money.protectCut _ q335 q13 q38 q41) q18 :); have q376 := (HeckeWeil.Money.flipEq _ _
     (HeckeWeil.Money.DB.mulLogP _ _ q375) :); have q377 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q362 q368) q374 q376 :); have q378 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q311 q337)
     (HeckeWeil.Money.stepLL _ _ _ q356 q377) :); have q427 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2560000000 _ _ _ _ (@HeckeWeil.Money.payRight 2560000000 _ _ _ _ q350)) q426 (@HeckeWeil.Money.DB.logPosLt _ _
     (HeckeWeil.Money.DB.mulPP _ _ q354 q15) q32) :); have q437 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q432 q436 (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (@HeckeWeil.Money.Bridge.right _) q375 q12) :);
     have q472 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q427 q437) q471 :); have q473 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q405 q421) q472 :); have q474 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q296 q378) q473 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q260 q474) :) :); (HeckeWeil.Money.refuteLe _ _ q476 :) :); have q572 := (fun
     (q567 : (0 < (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X) :)) (q568 : (0 ≤ (((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log
     (Nat.cast (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ :)) => have q571 := (fun (q569 : (NNReal.toReal q1 ^ 4 * rate X ≤ 0 :)) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.mulNB _ _ q568 q569) q567 :);
     (HeckeWeil.Money.refuteLe _ _ q571 :) :); have q577 := (fun (q573 : (0 < HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X)) :)) => have q576 := (fun (q574 : ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * (NNReal.toReal q1 ^ 4 * rate X) ≤ 0 :)) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.np _ _ (@HeckeWeil.Money.DB.scaleSame 999999 0 _) q574) q573 :);
     (HeckeWeil.Money.refuteLe _ _ q576 :) :); have q590 := (HeckeWeil.Money.Translate.rpowN (NNReal.toReal q1) 4 :); have q591 := (HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (NNReal.toReal q1))
     (HeckeWeil.Money.NormLemma.qp_nat 3) :); have q592 := (HeckeWeil.Money.NormLemma.rpnat (NNReal.toReal q1) 3 :); have q593 := (HeckeWeil.Money.NormLemma.tr _ _ _ q590 (HeckeWeil.Money.NormLemma.tr _ _ _ q591 q592) :);
     have q594 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q589 q593 :); have q613 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q594 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q612) :);
     have q614 := (HeckeWeil.Money.NormLemma.tr _ _ _ q613 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm _ _))) :); have q615 := (HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q614 :); have q616 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr
     (rate X)) q615 :); have q617 := (HeckeWeil.Money.NormLemma.ticomm (rate X) (HeckeWeil.Money.NormLemma.qp 999999 0 * ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * NNReal.toReal q1 ^ 4) :) :); have q618 := (HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 999999 0) ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ * NNReal.toReal q1 ^ 4 :) (rate X) :); have q620 := (HeckeWeil.Money.NormLemma.tiass ((((HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast
     (Param.r u))) ^ HeckeWeil.Money.NormLemma.qp 0 9) ^ 6)⁻¹ :) (NNReal.toReal q1 ^ 4 :) (rate X) :); have q621 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q619 q620 :); have q622 := (HeckeWeil.Money.NormLemma.tr _ _ _ q617
     (HeckeWeil.Money.NormLemma.tr _ _ _ q618 q621) :); have q632 := (HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q616 q622) q631 :); have q641 := (fun (q636 : (0 < NNReal.toReal q1 ^ 4 * rate X :))
     (q637 : (0 ≤ NNReal.toReal q1 ^ 4 :)) => have q640 := (fun (q638 : rate X ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q637 q638) q636 :); (HeckeWeil.Money.refuteLe _ _ q640 :) :);
     have q657 := (HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) 0.001) _ _ (HeckeWeil.Money.NormLemma.rr (NNReal.toReal q1)) q656 :); have q668 := (fun (q4 : 1 ≤ NNReal.toReal q1) (q5 : @And (@LE.le ℝ _
     (NNReal.toReal q1) (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) 0.001)) (displ 0 x = ENNReal.ofReal (rate X) • gaussianReal 0 q1)) => have q645 := (HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q4 :); have q666 := (fun (q6 : @LE.le ℝ _
     (NNReal.toReal q1) (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) 0.001)) (q7 : displ 0 x = ENNReal.ofReal (rate X) • gaussianReal 0 q1) => have q8 := (@gaussian_clip_weighted _ _ qi2 _ _ _ _ q7 (@rate_nonneg X qi1.toWBTCone.toAxis) (scope_pos u) :);
     have q658 := (HeckeWeil.Money.DB.logPosLe _ _ q645 (HeckeWeil.Money.Translate.yes _ _ q657 q6) :); have q665 := (fun (q9 : (@Not (@LE.le ℝ _ (rate X * (OfScientific.ofScientific 1 false 6 * NNReal.toReal q1 ^ 4 / scope u ^ 6))
     (@HDiv.hDiv ℝ ℝ ℝ _ (rate X) (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) 0.5))) :)) => have q633 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q632 q9) :); have q634 := (HeckeWeil.Money.protectCut _ q577
     (HeckeWeil.Money.stepLT _ _ _ q581 q633) :); have q635 := (HeckeWeil.Money.protectCut _ q572 q634 (@HeckeWeil.Money.DB.Same.nn _ _ (@HeckeWeil.Money.DB.invSame _) (@HeckeWeil.Money.DB.evenNN _ 3)) :);
     have q642 := (HeckeWeil.Money.protectCut _ q641 q635 (HeckeWeil.Money.DB.evenNN (NNReal.toReal q1) 2) :); have q664 := (HeckeWeil.Money.protectCut _ q477 (HeckeWeil.Money.protectCut _ q505) q518 q542 q566
     (HeckeWeil.Money.DB.mulLogP _ _ q635) q642 (@HeckeWeil.Money.DB.mulLogP _ _ q634) (@HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q581 q633)) q644 (HeckeWeil.Money.DB.rpLog _ _ _ q533 q534) q658
     (@HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q562) q659 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) (HeckeWeil.Money.LogConst.splitLog 624 24 2 0 rfl) q660
     (HeckeWeil.Money.LogConst.splitLog 63 1 6 0 rfl) q661 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q633 (@Real.log_exp _) q662 (HeckeWeil.Money.DB.powLog (NNReal.toReal q1) 4) (@Real.log_inv _)
     (@HeckeWeil.Money.DB.powLog _ 6) (HeckeWeil.Money.NormLemma.qp_pos 0 9) (@Real.log_inv _) q663 :); (HeckeWeil.Money.badPair _ _ q664 q578 :) :); (LE.le.trans q8 (Classical.byContradiction q665) :) :); (@And.casesOn _ _ (fun
     (x525 : @And (@LE.le ℝ _ (NNReal.toReal q1) (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) 0.001)) (displ 0 x = ENNReal.ofReal (rate X) • gaussianReal 0 q1)) => @LE.le ℝ _ (dist x (clip x (-scope u) (scope u)) ^ 2) (@HDiv.hDiv ℝ ℝ ℝ _ (rate X)
     (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) 0.5)) :) q5 q666 :) :); (@And.casesOn _ _ (fun (x526 : @And (1 ≤ NNReal.toReal q1) (@And (@LE.le ℝ _ (NNReal.toReal q1) (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) 0.001)) (displ 0 x = ENNReal.ofReal
                                                                (rate X) • gaussianReal 0 q1))) => @LE.le ℝ _ (dist x (clip x (-scope u) (scope u)) ^ 2) (@HDiv.hDiv ℝ ℝ ℝ _ (rate X) (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) 0.5)) :) q2 q668 :)
   exact @Exists.casesOn _ _ (fun (x295 : Normal u x) => @LE.le ℝ _ (dist x (clip x (-scope u) (scope u)) ^ 2) (@HDiv.hDiv ℝ ℝ ℝ _ (rate X) (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) 0.5)) :) hx q670)


lemma Normal.bounds (hx : Normal u x) {a b : ℝ} (h : a ≤ b) :
    len (cut x a) - len (cut x b) ≤ rate X * (b-a) := by
  obtain ⟨v,hv,-,law⟩ := hx
  have hv' : v ≠ 0 := by exact_mod_cast ne_of_gt (zero_lt_one.trans_le hv)
  rw [← tail_displ, ← tail_displ, ← measureReal_sdiff (Ici_subset_Ici.mpr h) measurableSet_Ici,
    Ici_sdiff_Ici, law, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal rate_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ rate_nonneg
  rw [gaussianReal_apply_eq_integral _ hv']
  rw [ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ ≤ ∫ _t in Ico a b, (1 : ℝ) := integral_mono (integrable_gaussianPDFReal _ _).integrableOn
      (integrable_const _) fun t => by
        rw [gaussianPDFReal]
        apply OAI.OrderedMultiplication.mul_le_one_of_nonneg_right _ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        apply inv_le_one_of_one_le₀
        rw [Real.one_le_sqrt]
        nlinarith [Real.two_le_pi]
    _ = b - a := by rw [setIntegral_const, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr h),
      smul_eq_mul, mul_one]

structure Opp (u : Param) (x y : X) : Prop where
  forward : Normal u x
  back : Normal u y
  eq : cadd x y = 0
  small : size x ^ 2 ≤ rate X * u.L ^ (0.001:ℝ)


lemma Opp.transport (hx : Opp u x y) {c : ℝ} {r : Obj X → Obj Y} (hr : Embed c r) :
    Opp u (push r x : Y) (push r y) where
  forward := hx.forward.through hr.toGrade
  back := hx.back.through hr.toGrade
  eq := by rw [← hr.push_cadd, hx.eq, hr.toPush.push_zero]
  small := by
    rw [hr.toGrade.size_push_sq, hr.toGrade.rate_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx.small hr.nonneg

lemma Opp.compl (hx : Opp u x y) (t) : IsCompl (cut x t) (cut y (-t)) :=
  isCompl_cut hx.eq (hx.forward.nobump t)

lemma Opp.center (hx : Opp u x y) {c : ℝ} {r : Obj X → Obj Y} (hr : Grade c r) :
    len (clip (push r x : Y) (-scope u) (scope u)) +
    len (clip (push r y : Y) (-scope u) (scope u)) = 0 := by
  rw [← hr.toPush.push_clip, ← hr.toPush.push_clip, hr.len_push, hr.len_push, ← mul_add,
    ← len_cadd, clip_opposite hx.eq (scope_pos _).le, len_zero, mul_zero]

end Chi
end OAI.NumberTheory.ShaFiniteness
