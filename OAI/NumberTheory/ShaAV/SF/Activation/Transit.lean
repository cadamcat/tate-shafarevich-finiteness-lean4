-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Recenter
import OAI.NumberTheory.ShaAV.SF.Activation.Bandwidth
import OAI.NumberTheory.ShaFiniteness.Activation.Perturb

/- Modified from ShaFiniteness.Activation.Transit; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q))
variable (m : FinEmb d.K d.arena.p)

local notation "iris" => Board.Eye.iris (c.day m)
local notation "see" => Board.Eye.see (c.day m)

local notation "band₀" => Jets.band d.n (scale c.q)
local notation "low" => d.script.lift (Op.mask (lowRows w.probe band₀))
local notation "high" => d.script.lift (Op.mask (highRows w.probe band₀))

/-- In low rows V intertwines U and G at high precision. -/
def Transit (V U G : d.script.Bop) : Prop :=
  (low * (V * U - G * V)).DivAt m (10 * scale c.q * u.P)

private lemma split : see high + see low = 1 := by
  rw [← (c.day m).see_add (Script.valid_mask _) (Script.valid_mask _),
    show high + low = 1 from funext fun _ => high_low .., (c.day m).see_one]

variable {c w m} {V U G : d.script.Bop}
variable (v : (c.day m).Turn V) (a : (c.day m).Turn U)
  (b : (c.day m).Turn G) (h : c.Transit w m V U G)
include v a b h

private lemma error_rank :
    len (see V * see U - see G * see V).range ≤ scale c.q * u.P / u.L := by
  let Δ := see V * see U - see G * see V
  have van : see low * Δ = 0 := by
    have r := v.valid.mul a.valid
    have s := b.valid.mul v.valid
    unfold Δ
    rw [← (c.day m).see_mul v.valid a.valid, ← (c.day m).see_mul b.valid v.valid,
      ← (c.day m).see_sub r s, ← (c.day m).see_mul (Script.valid_mask _) (r.sub s)]
    exact (c.day m).see_eq_zero ((Script.valid_mask _).mul (r.sub s)) h
  have sub : Δ.range ≤ (see high).range := by
    have eq : Δ = see high * Δ := by
      calc
        _ = (see high + see low) * Δ := by rw [split, one_mul]
        _ = _ := by rw [add_mul, van, add_zero]
    rw [eq, ← Obj.Hom.map_top, Obj.Hom.mul_map]
    exact Obj.Hom.map_le_range ..
  have size : len (c.P.act high).range ≤ (actSlot c.q).width * (21 / u.L ^ 2) := by
    change len (c.P.vert (Op.mask _)).range ≤ _
    rw [c.full.rank_vert (Op.pure_mask _) (Op.rat_mask _), c.vol]
    exact mul_le_mul_of_nonneg_left w.high_rank (actSlot c.q).width_pos.le
  refine (len_mono sub).trans (((c.day m).len_range_le (Script.valid_mask _)).trans ?_)
  refine (mul_le_mul_of_nonneg_left size u.P_pos.le).trans ?_
  rw [actSlot_width]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := scale c.q
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19)
   let q4 := q2 * ParamV.P u
   let q5 : ℝ := Nat.cast (Param.r u.base)
   let q6 := Real.log q5
   have q7 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q17 := fun (q8 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q9 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q11 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q8 :); have q12 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q9 :); have q16 := (fun (q10 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q14 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q13 q10 :); have q15 := (HeckeWeil.Money.stepTT _ _ _ q11 (HeckeWeil.Money.stepTT _ _ _ q12 q14) :);
     (HeckeWeil.Money.crash _ q15 :) :); (HeckeWeil.Money.refuteLt _ _ q16 :)
   have q18 := HeckeWeil.Money.protectCut _ q17 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q19 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q7 2) HeckeWeil.Money.DB.onePos q18
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q22 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q21
   have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ q22 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q24 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q23
   let q25 : ℝ := Nat.cast u.base.t
   have q26 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q24) (HeckeWeil.Money.NormLemma.rr q25)
   have q27 := HeckeWeil.Money.Translate.yes _ _ q26 (Param.t_big u.base)
   have q28 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q27
   let q30 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q25)
   let q31 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q25
   have q34 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q30) _ (HeckeWeil.Money.payLeaf 0 1 q31)
   have q35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q34
   have q36 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q31) _ (HeckeWeil.Money.payLeaf 1 1 q30)
   have q37 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q36
   have q42 := fun (q29 : q30 = q31) (q32 : q30 ≤ q6) => have q38 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q35 q37 (HeckeWeil.Money.flipEq _ _ q29) :); have q41 := (fun (q33 : q6 < q31) => have q39 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q30 q6 q37 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payLeaf 1 1 q6)) q32) (@HeckeWeil.Money.payLt 0 _ _ _ q6 q31 (@HeckeWeil.Money.payLeft 1 _ _ _ q6
     (@HeckeWeil.Money.payLeaf 1 1 q6)) q35 q33) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q38 q39) :) :); (HeckeWeil.Money.refuteLt _ _ q41 :)
   have q43 := HeckeWeil.Money.NormLemma.ticomm q25 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q44 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q45 := HeckeWeil.Money.DB.rpPos _ q25 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q25 q25
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q25)))
   have q47 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q46
   have q48 := HeckeWeil.Money.Translate.yes _ _ q47 (Param.r_eq u.base)
   have q49 := HeckeWeil.Money.DB.logPosLe _ _ q45 (HeckeWeil.Money.flipEq _ _ q48)
   have q50 := HeckeWeil.Money.protectCut _ q42 (HeckeWeil.Money.DB.rpLog _ _ _ q43 q44) q49
   have q51 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q6) (HeckeWeil.Money.DB.mulPP _ _ q19 q28) q50
   let q53 := HeckeWeil.Money.NormLemma.qp 99 0 * q6
   have q57 := fun (q52 : q53 ≤ 0) => have q56 := (fun (q54 : 0 < q6) => have q55 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q6) q54 :); (HeckeWeil.Money.absurdLt _ _ q55 q52 :) :);
     (HeckeWeil.Money.refuteLt _ _ q56 :)
   let q59 := q53⁻¹
   have q63 := fun (q58 : q59 ≤ 0) => have q62 := (fun (q60 : 0 < q53) => have q61 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q53) q60 :); (HeckeWeil.Money.absurdLt _ _ q61 q58 :) :); (HeckeWeil.Money.refuteLt _ _ q62 :)
   let q65 := HeckeWeil.Money.scale 1 q53
   let q66 := HeckeWeil.Money.scale 100 q6
   let q74 := Real.log q25
   let q85 := q59 * q4
   let q86 := q53 ^ 2
   let q87 := q86⁻¹
   let q88 := q87 * q4
   let q89 := HeckeWeil.Money.NormLemma.qp 20 9 * q88
   let q93 := Real.log q87
   let q94 := Real.log q86
   let q96 := Real.log q53
   let q98 := Real.log q59
   let q101 := HeckeWeil.Money.scale 8192000 (Real.log q6)
   let q102 := HeckeWeil.Money.scale 16384000 (Real.log 1) + q101
   let q103 := HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202952006000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q102
   let q104 := HeckeWeil.Money.scale 567869440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q103
   let q105 := HeckeWeil.Money.scale 8192000 (Real.log q4)
   let q106 := Real.log q85
   let q107 := HeckeWeil.Money.scale 8192000 q106
   let q108 := HeckeWeil.Money.scale 8192000 q94
   let q109 := q107 + q108
   let q110 := q105 + q109
   have q111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 8192000 q98) _ (HeckeWeil.Money.payLeaf 16384000 8192000 q96)
   have q112 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q110 _ q111)
   let q113 := HeckeWeil.Money.scale 8192000 q93
   let q114 := HeckeWeil.Money.scale 8192000 (Real.log q88)
   let q115 := Real.log q89
   let q116 := q114 + HeckeWeil.Money.scale 8192000 q115
   let q117 := q113 + q116
   let q118 := Real.log q31
   let q119 := HeckeWeil.Money.scale 8192000 q118
   let q120 := HeckeWeil.Money.scale 8192000 q74 + HeckeWeil.Money.scale 8192000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q121 := q119 + q120 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 24576000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q122 := q117 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9)) + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 8192000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))))) + q121
   have q123 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q112)
   have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 8192000 8192000 q98)
   have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24576000 q96) _ q124
   have q126 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q110 _ q125)
   let q128 := HeckeWeil.Money.scale 16384000 q98
   let q129 := HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q128
   have q130 := HeckeWeil.Money.payLeft _ _ _ q129 _ (HeckeWeil.Money.payLeaf 8192000 16384000 q96)
   have q131 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q110 _ q130)
   let q132 := HeckeWeil.Money.scale 8192000 q96
   let q133 := q132 + q129
   let q134 := q133 + q110
   let q135 := q104 + q134
   have q136 := HeckeWeil.Money.payScale 8192000 2 (q135 + q122) (q104 + (HeckeWeil.Money.scale 24576000 q96 + q129 + q110) + q122) q96 (HeckeWeil.Money.payLeft _ _ _ q122 _ q131)
   have q137 := HeckeWeil.Money.payRight _ _ _ q133 _ (@HeckeWeil.Money.payRight 8192000 q109 _ q105 q94 (@HeckeWeil.Money.payRight 8192000 q108 _ q107 q94 (@HeckeWeil.Money.payLeaf 8192000 8192000 q94)))
   have q138 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payRight _ _ _ q104 _ q137)
   have q140 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9)) + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 8192000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) _ (@HeckeWeil.Money.payLeft 8192000 _ q113 q116 q93 (@HeckeWeil.Money.payLeaf 0 8192000 q93))
   have q141 := HeckeWeil.Money.payRight _ _ _ (q104 + (q133 + (q105 + (q107 + HeckeWeil.Money.scale 16384000 q94)))) _ (HeckeWeil.Money.payLeft _ _ _ q121 _ q140)
   have q143 := HeckeWeil.Money.payLeaf 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 81920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q144 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q143
   have q145 := HeckeWeil.Money.payLeft _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q144)
   let q146 := HeckeWeil.Money.scale 0 q93 + q116
   let q147 := q146 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9)) + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 8192000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))))
   let q148 := q147 + q121
   let q149 := HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q103 + q134
   let q150 := q149 + q148
   have q151 := HeckeWeil.Money.payScale 8192000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q150 (q135 + q148) 1 (HeckeWeil.Money.payLeft _ _ _ q148 _ q145)
   have q152 := HeckeWeil.Money.payLeaf 8192000 8192000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1) _ q152
   have q154 := HeckeWeil.Money.payLeft _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q153)
   have q155 := HeckeWeil.Money.payScale 8192000 1 q150 (HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 16384000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q103 + q134 + q148)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q148 _ q154)
   have q157 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 24576000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 8192000 q120 _ q119 _ (@HeckeWeil.Money.payRight 8192000 _ _ _ _ (@HeckeWeil.Money.payLeaf 8192000 8192000 _)))
   have q158 := HeckeWeil.Money.payRight _ _ _ q149 _ (HeckeWeil.Money.payRight _ _ _ q147 _ q157)
   have q162 := HeckeWeil.Money.payLeaf 16384000 16384000 (Real.log 1)
   have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202952006000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q101 _ q162)
   have q164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q163
   let q165 := q119 + (HeckeWeil.Money.scale 8192000 q74 + HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q166 := q165 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 24576000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q167 := HeckeWeil.Money.payLeft _ _ _ (q147 + q166) _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q164)
   have q169 := HeckeWeil.Money.payLeaf 0 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9))
   have q170 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 8192000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q169
   have q171 := HeckeWeil.Money.payLeft _ _ _ q166 _ (HeckeWeil.Money.payRight _ _ _ q146 _ q170)
   let q172 := HeckeWeil.Money.scale 32768000 (Real.log 1) + q101
   let q173 := HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202952006000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q172) + q134
   have q174 := HeckeWeil.Money.payLeaf 8192000 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))
   have q175 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q174
   have q176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9))) _ q175
   have q177 := HeckeWeil.Money.payLeft _ _ _ q166 _ (HeckeWeil.Money.payRight _ _ _ q146 _ q176)
   let q178 := q146 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 8192000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q179 := HeckeWeil.Money.payLeaf 0 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
   have q180 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24576000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q179
   have q181 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q165 _ q180)
   have q182 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q173 _ q181)
   have q183 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q173 _ q177) q182
   have q185 := HeckeWeil.Money.payLeaf 16384000 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q185
   have q187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q186
   have q188 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q165 _ q187)
   let q189 := HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202943814000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q172)
   let q190 := q189 + q134
   let q191 := q178 + (q165 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 24576000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q192 := HeckeWeil.Money.payScale 8192000 1 (q190 + (q178 + (q165 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 16384000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q190 + q191) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q190 _ q188)
   have q193 := HeckeWeil.Money.payLeaf 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202943814000 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q172 _ q193)
   have q195 := HeckeWeil.Money.payLeft _ _ _ q191 _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q194)
   have q196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q179
   have q197 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q165 _ q196)
   have q200 := HeckeWeil.Money.payLeaf 0 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q200
   have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q201
   have q203 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q165 _ q202)
   let q204 := q178 + (q165 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q205 := HeckeWeil.Money.payScale 8192000 2 (q190 + q204) (q190 + (q178 + (q165 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 16384000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q190 _ q203)
   have q206 := HeckeWeil.Money.payLeaf 0 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q206
   have q208 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q207
   have q209 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q165 _ q208)
   have q210 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q205 (HeckeWeil.Money.payRight _ _ _ q190 _ q209)
   have q211 := HeckeWeil.Money.payLeft _ _ _ q110 _ (@HeckeWeil.Money.payRight 8192000 q129 _ q132 _ (@HeckeWeil.Money.payLeft 8192000 _ _ q128 _ (@HeckeWeil.Money.payLeaf 8192000 8192000 _)))
   have q212 := HeckeWeil.Money.payLeft _ _ _ q204 _ (HeckeWeil.Money.payRight _ _ _ q189 _ q211)
   let q214 := q132 + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q128)
   let q215 := q214 + q110
   have q216 := HeckeWeil.Money.payLeaf 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202927430000 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q217 := HeckeWeil.Money.scale 24576000 (Real.log 1) + q101
   have q218 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q217 _ q216)
   have q219 := HeckeWeil.Money.payLeft _ _ _ q204 _ (HeckeWeil.Money.payLeft _ _ _ q215 _ q218)
   let q220 := HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202927430000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q217)
   let q221 := q220 + q215
   have q222 := HeckeWeil.Money.payScale 8192000 2 (q221 + q204) (HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202943814000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q217) + q215 + q204) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q219
   have q223 := HeckeWeil.Money.payLeaf 24576000 8192000 (Real.log 1)
   have q224 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202943814000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q101 _ q223)
   have q225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q224
   have q226 := HeckeWeil.Money.payLeft _ _ _ q204 _ (HeckeWeil.Money.payLeft _ _ _ q215 _ q225)
   have q227 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q206
   have q228 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q227
   have q229 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q165 _ q228)
   have q231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q93) _ (@HeckeWeil.Money.payRight 8192000 _ _ q114 q115 (@HeckeWeil.Money.payLeaf 0 8192000 q115))
   have q232 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 8192000 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) _ q231
   let q233 := q165 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q234 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q232)
   have q235 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 8192000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q169
   have q236 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q93 + (q114 + HeckeWeil.Money.scale 0 q115)) _ q235
   have q237 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q236)
   have q238 := HeckeWeil.Money.payLeaf 8192000 8192000 (Real.log q88)
   have q239 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q115) _ q238
   have q240 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q93) _ q239
   have q241 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 8192000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) _ q240
   have q242 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q241)
   have q248 := HeckeWeil.Money.payLeft _ _ _ (q114 + HeckeWeil.Money.scale 0 q115) _ (HeckeWeil.Money.payLeaf 0 8192000 q93)
   have q249 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 8192000
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) _ q248
   have q250 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q249)
   have q251 := HeckeWeil.Money.payRight _ _ _ q220 _ (@HeckeWeil.Money.payRight 8192000 q110 _ q214 _ (@HeckeWeil.Money.payLeft 8192000 q105 _ q109 _ (@HeckeWeil.Money.payLeaf 8192000 8192000 _)))
   let q252 := q113 + (q114 + HeckeWeil.Money.scale 0 q115)
   let q253 := q252 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 8192000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))))
   let q254 := q253 + q233
   have q255 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q250 (HeckeWeil.Money.payLeft _ _ _ q254 _ q251)
   have q260 := fun (q256 : 0 < q89) => have q259 := (fun (q257 : q88 ≤ 0) => have q258 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 20 9 q88) q257 :); (HeckeWeil.Money.absurdLe _ _ q258 q256 :) :);
     (HeckeWeil.Money.refuteLe _ _ q259 :)
   let q263 := HeckeWeil.Money.scale 16384000 (Real.log q4) + q109
   have q264 := HeckeWeil.Money.payLeft _ _ _ q263 _ (@HeckeWeil.Money.payRight 8192000 q129 _ q132 _ (@HeckeWeil.Money.payLeft 8192000 _ _ q128 _ (@HeckeWeil.Money.payLeaf 8192000 8192000 _)))
   let q265 := HeckeWeil.Money.scale 24576000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log q6)
   let q266 := HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202927430000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q265
   let q267 := HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q266
   have q268 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q267 _ q264)
   have q269 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24576000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 8192000 (Real.log q6))
   have q270 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202927430000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q269
   have q271 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q270
   have q272 := HeckeWeil.Money.payLeft _ _ _ (q214 + q263) _ q271
   have q273 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q268 (HeckeWeil.Money.payLeft _ _ _ q254 _ q272)
   have q274 := HeckeWeil.Money.payRight _ _ _ q267 _ (@HeckeWeil.Money.payLeft 8192000 q133 _ q263 q96 (@HeckeWeil.Money.payLeft 8192000 q132 _ q129 q96 (@HeckeWeil.Money.payLeaf 8192000 8192000 q96)))
   have q280 := fun (q275 : 0 < q86) (q276 : 0 ≤ q53) => have q279 := (fun (q277 : q53 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 q276 q277) q275 :); (HeckeWeil.Money.refuteLe _ _ q279 :)
   have q285 := fun (q281 : 0 < q87) => have q284 := (fun (q282 : q86 ≤ 0) => have q283 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q86) q282 :); (HeckeWeil.Money.absurdLe _ _ q283 q281 :) :);
     (HeckeWeil.Money.refuteLe _ _ q284 :)
   have q291 := fun (q286 : 0 < q88) (q287 : 0 ≤ q4) => have q290 := (fun (q288 : q87 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q288 q287) q286 :); (HeckeWeil.Money.refuteLe _ _ q290 :)
   have q297 := fun (q293 : 0 ≤ q59) => have q296 := (fun (q294 : q53 < 0) => have q295 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame q53) q294 :); (HeckeWeil.Money.absurdLt _ _ q295 q293 :) :);
     (HeckeWeil.Money.refuteLt _ _ q296 :)
   have q301 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384000 q96) _ q124
   have q302 := HeckeWeil.Money.payRight _ _ _ q267 _ (HeckeWeil.Money.payLeft _ _ _ q110 _ q301)
   have q303 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384000 q96 + q129) _ (@HeckeWeil.Money.payLeft 8192000 q105 _ q109 _ (@HeckeWeil.Money.payLeaf 8192000 8192000 _))
   have q304 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q267 _ q303)
   have q305 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q254 _ q302) q304
   let q306 := HeckeWeil.Money.scale 16384000 q96 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 8192000 q98)
   have q307 := HeckeWeil.Money.payRight _ _ _ q306 _ (@HeckeWeil.Money.payRight 8192000 q109 _ q105 q106 (@HeckeWeil.Money.payLeft 8192000 q107 _ q108 q106 (@HeckeWeil.Money.payLeaf 8192000 8192000 q106)))
   have q308 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q267 _ q307)
   have q313 := HeckeWeil.Money.payLeaf 0 8192000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q313
   have q315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9))) _ q314
   let q316 := HeckeWeil.Money.scale 0 q74 + HeckeWeil.Money.scale 16384000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q317 := HeckeWeil.Money.payLeft _ _ _ (q119 + q316 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q252 _ q315)
   let q318 := q306 + (q105 + (HeckeWeil.Money.scale 16384000 q106 + q108))
   let q319 := q267 + q318
   have q320 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 8192000 q316 _ q119 q74 (@HeckeWeil.Money.payLeft 8192000 _ _ _ q74 (@HeckeWeil.Money.payLeaf 0 8192000 q74)))
   have q321 := HeckeWeil.Money.payRight _ _ _ q319 _ (HeckeWeil.Money.payRight _ _ _ q253 _ q320)
   have q322 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q319 _ q317) q321
   let q323 := q252 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q324 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 8192000 q119 _ q316 q118 (@HeckeWeil.Money.payLeaf 8192000 8192000 q118))
   have q325 := HeckeWeil.Money.payRight _ _ _ q319 _ (HeckeWeil.Money.payRight _ _ _ q323 _ q324)
   have q328 := HeckeWeil.Money.payLeaf 0 567787520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1
   have q329 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q328
   have q330 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payLeft _ _ _ q266 _ q329)
   let q331 := HeckeWeil.Money.scale 16384000 q118
   let q332 := q331 + q316
   let q333 := q323 + (q332 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q334 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q266 + q318 + q333
   have q335 := HeckeWeil.Money.payScale 81920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020289964 6931 q334 (q319 + q333) 1 (HeckeWeil.Money.payLeft _ _ _ q333 _ q330)
   have q336 := HeckeWeil.Money.payLeaf 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202927430000 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202899640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q337 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q265 _ q336)
   have q338 := HeckeWeil.Money.payLeft _ _ _ q333 _ (HeckeWeil.Money.payLeft _ _ _ q318 _ q337)
   let q339 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1638400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000405827070000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q265) + q318 + q333
   have q340 := HeckeWeil.Money.payScale 81920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020289964 10000 q334 q339 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q338
   have q341 := HeckeWeil.Money.payLeaf 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202956700000 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202870370000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q342 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q265 _ q341)
   have q343 := HeckeWeil.Money.payLeft _ _ _ q333 _ (HeckeWeil.Money.payLeft _ _ _ q318 _ q342)
   let q344 := HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202956700000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q265
   let q345 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q344 + q318 + q333
   have q346 := HeckeWeil.Money.payScale 81920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020287037 10000 q345 q339 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q343
   have q347 := HeckeWeil.Money.payLeaf 0 567869440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1
   have q348 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q347
   have q349 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payLeft _ _ _ q344 _ q348)
   let q350 := HeckeWeil.Money.scale 567869440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q344 + q318 + q333
   have q351 := HeckeWeil.Money.payScale 81920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020287037 6932 q345 q350 1 (HeckeWeil.Money.payLeft _ _ _ q333 _ q349)
   have q354 := HeckeWeil.Money.payLeaf 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202899640000 57060000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q355 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567869440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q265 _ q354)
   have q356 := HeckeWeil.Money.payLeft _ _ _ q333 _ (HeckeWeil.Money.payLeft _ _ _ q318 _ q355)
   let q357 := HeckeWeil.Money.scale 567869440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202899640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q265)
   let q358 := q357 + q318
   let q359 := q358 + q333
   have q360 := HeckeWeil.Money.payScale 6000 9510 q359 q350 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q356
   have q361 := HeckeWeil.Money.payLeaf 0 24576000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q361
   have q363 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q362
   have q364 := HeckeWeil.Money.payRight _ _ _ q323 _ (HeckeWeil.Money.payRight _ _ _ q332 _ q363)
   have q365 := HeckeWeil.Money.payScale 6000 4096 q359 (q358 + (q323 + (q332 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 24576000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q358 _ q364)
   have q366 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 24576000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 8192000 _ q316 q331 _ (@HeckeWeil.Money.payRight 8192000 _ _ _ _ (@HeckeWeil.Money.payLeaf 8192000 8192000 _)))
   have q367 := HeckeWeil.Money.payRight _ _ _ q358 _ (HeckeWeil.Money.payRight _ _ _ q323 _ q366)
   have q368 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 24576000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 8192000 _ q120 q331 q74 (@HeckeWeil.Money.payLeft 8192000 _ _ _ q74 (@HeckeWeil.Money.payLeaf 0 8192000 q74)))
   have q369 := HeckeWeil.Money.payRight _ _ _ q358 _ (HeckeWeil.Money.payRight _ _ _ q323 _ q368)
   have q370 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 0 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) _ (@HeckeWeil.Money.payRight 8192000 _ q116 q113 q115 (@HeckeWeil.Money.payRight 8192000 _ _ q114 q115 (@HeckeWeil.Money.payLeaf 0 8192000 q115)))
   have q371 := HeckeWeil.Money.payLeft _ _ _ (q331 + q120 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 24576000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q370
   let q372 := q306 + q110
   let q373 := q357 + q372
   let q378 := q117 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q379 := HeckeWeil.Money.payLeft _ _ _ q120 _ (HeckeWeil.Money.payLeaf 8192000 8192000 q118)
   have q380 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 24576000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 8192000
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q379
   have q381 := HeckeWeil.Money.payRight _ _ _ q373 _ (HeckeWeil.Money.payRight _ _ _ q378 _ q380)
   let q382 := q378 + q121
   have q383 := HeckeWeil.Money.payLeft _ _ _ q382 _ (@HeckeWeil.Money.payLeft 8192000 q357 _ q372 _ (@HeckeWeil.Money.payRight 8192000 _ _ _ _ (@HeckeWeil.Money.payRight 8192000 q265 q217 _ _ q269)))
   have q385 := HeckeWeil.Money.payLeaf 16384000 8192000 (Real.log 1)
   have q386 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202899640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q101 _ q385)
   have q387 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567869440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q386
   have q388 := HeckeWeil.Money.payLeft _ _ _ q382 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q387)
   have q389 := HeckeWeil.Money.payLeaf 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202899640000 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q390 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567869440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q389)
   have q391 := HeckeWeil.Money.payLeft _ _ _ q382 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q390)
   let q392 := HeckeWeil.Money.scale 567869440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202916024000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q102) + q372
   have q393 := HeckeWeil.Money.payScale 8192000 2 (HeckeWeil.Money.scale 567869440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202899640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q102) + q372 + q382) (q392 + q382) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q391
   have q394 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q393 (@HeckeWeil.Money.payRight 8192000 q382 _ q392 _ (@HeckeWeil.Money.payLeft 8192000 q378 _ q121 _ (@HeckeWeil.Money.payRight 8192000 _ _ q117 _ q315)))
   have q395 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9))) _ q175
   have q396 := HeckeWeil.Money.payLeft _ _ _ q121 _ (HeckeWeil.Money.payRight _ _ _ q117 _ q395)
   let q397 := q392 + q122
   have q398 := HeckeWeil.Money.payScale 2000 4096 q397 (q392 + (q117 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 9)) + (HeckeWeil.Money.scale 16384000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 8192000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + q121)) (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) (HeckeWeil.Money.payRight _ _ _ q392 _ q396)
   have q399 := HeckeWeil.Money.payLeaf 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202916024000 35982000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q400 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567869440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140629740484 1 + HeckeWeil.Money.scale 8192000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q399)
   have q401 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q400)
   have q402 := HeckeWeil.Money.payScale 2000 17991 q397 (q104 + q372 + q122) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q401
   have q407 := fun (q64 : q65 = q66 → q30 = q31 → 0 < q53 → q6 ≤ q30 → 0 < q31) (q67 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q68 : q31 ≤ q6) (q69 : 0 < q4) (q70 : q6 ≤ q30) (q71 : q30 = q31) (q72 : 0 ≤ q4) (q73 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q74) (q75 : HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 20 0)) ≤ HeckeWeil.Money.scale 17991 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q76 : HeckeWeil.Money.scale 9510 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0))) (q77 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q78 : Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q79 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q80 : Real.log (HeckeWeil.Money.NormLemma.qp 20 9) = Real.log (HeckeWeil.Money.NormLemma.qp 20 0) + -Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) (q81 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q82 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) (q83 : Real.log 1 = 0) (q84 : q85 < q89) (q90 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q91 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q92 : q93 = -q94) (q95 : q94 = HeckeWeil.Money.scale 2 q96) (q97 : q98 = -q96) (q99 : q65 = q66) => have q127 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q123 (HeckeWeil.Money.payLeft _ _ _ q122 _ q126)
     (@HeckeWeil.Money.flipEq q98 _ q97) :); have q139 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q136 q138 (@HeckeWeil.Money.flipEq q94 _ q95) :); have q142 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q141 (@HeckeWeil.Money.payNeg 8192000 _ _ q94
     (@HeckeWeil.Money.payLeft 8192000 q135 _ _ q94 (HeckeWeil.Money.payRight _ _ _ q104 _ q137))) (@HeckeWeil.Money.weakenEq q93 _ q92) :); have q156 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q151 q155 (@HeckeWeil.Money.flipEq _ _ q91) :);
     have q159 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q148 _ q154) q158 (@HeckeWeil.Money.flipEq _ _ q90) :); have q160 := (HeckeWeil.Money.stepLL _ _ _ q142 (HeckeWeil.Money.stepLL _ _ _ q156 q159) :);
     have q161 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q127 q139) q160 :); have q168 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 16384000 _) q167 (HeckeWeil.Money.flipEq _ _ q83) :);
     have q184 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q173 _ q171) q183 (@HeckeWeil.Money.weakenEq _ _ q80) :); have q198 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q192 q195)
     (HeckeWeil.Money.payRight _ _ _ q190 _ q197) (@HeckeWeil.Money.flipEq _ _ q79) :); have q199 := (HeckeWeil.Money.stepLL _ _ _ q168 (HeckeWeil.Money.stepLL _ _ _ q184 q198) :); have q213 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q210 q212
     (@HeckeWeil.Money.flipEq _ _ q78) :); have q230 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q222 q226) (HeckeWeil.Money.payRight _ _ _ q221 _ q229) (@HeckeWeil.Money.flipEq _ _ q77) :);
     have q352 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q335 q340 q82) (HeckeWeil.Money.payLt _ _ _ _ _ _ q346 q351 q81) :); have q403 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q388 q394 q67) (HeckeWeil.Money.payLe _ _ _ _ _ _ q398 q402 q75) :); have q406 := (fun (q100 : 0 ≤ q59) => have q243 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.mulNN _ _ q100 q72) q84 :);
     have q244 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q243) :); have q245 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q234 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q237 q242) q244 :);
     have q246 := (HeckeWeil.Money.stepLL _ _ _ q213 (HeckeWeil.Money.stepLL _ _ _ q230 q245) :); have q247 := (HeckeWeil.Money.stepLL _ _ _ q161 (HeckeWeil.Money.stepLL _ _ _ q199 q246) :); have q261 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.protectCut _ q260 q243) :); have q262 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q242 q255 (HeckeWeil.Money.weakenEq _ _ q261) :); have q292 := (HeckeWeil.Money.protectCut _ q291
     (HeckeWeil.Money.protectCut _ q260 q243) q72 :); have q298 := (HeckeWeil.Money.protectCut _ q280 (HeckeWeil.Money.protectCut _ q285 q292) (HeckeWeil.Money.protectCut _ q297 q100) :); have q299 := (HeckeWeil.Money.flipEq _ _
     (HeckeWeil.Money.DB.mulLogP _ _ q298) :); have q300 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q273 (HeckeWeil.Money.payLeft _ _ _ q254 _ q274) q299 :); have q309 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q53) q298 :);
     have q310 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q309 q69) :); have q311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q305 q308 (HeckeWeil.Money.flipEq _ _ q310) :); have q312 := (HeckeWeil.Money.stepLL _ _ _ q262
     (HeckeWeil.Money.stepLL _ _ _ q300 q311) :); have q326 := (HeckeWeil.Money.DB.mulLogP _ _ (q64 q99 q71 q298 q70) :); have q327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q322 q325 (HeckeWeil.Money.flipEq _ _ q326) :);
     have q353 := (HeckeWeil.Money.stepLT _ _ _ q312 (HeckeWeil.Money.stepLT _ _ _ q327 q352) :); have q374 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q309 q69) q84 :); have q375 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payLeft 8192000 _ q358 _ q106 (@HeckeWeil.Money.payRight 8192000 _ q318 q357 q106 q307)) (HeckeWeil.Money.payRight _ _ _ q373 _ q371) q374 :); have q376 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q367 q369 q73) q375 :); have q377 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q360 q365 q76) q376 :); have q384 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q381 q383
     (@HeckeWeil.Money.Bridge.cmpLe _ q31 q118 (@HeckeWeil.Money.Bridge.right q31) _ q6 _ (HeckeWeil.Money.Bridge.right q6) (q64 q99 q71 q298 q70) q68) :); have q404 := (HeckeWeil.Money.stepTL _ _ _ q377
     (HeckeWeil.Money.stepLL _ _ _ q384 q403) :); have q405 := (HeckeWeil.Money.stepLT _ _ _ q247 (HeckeWeil.Money.stepTT _ _ _ q353 q404) :); (HeckeWeil.Money.crash _ q405 :) :); (HeckeWeil.Money.refuteLe _ _ q406 :)
   let q413 := HeckeWeil.Money.scale 0 q53
   let q414 := HeckeWeil.Money.scale 100 q31 + HeckeWeil.Money.scale 100 q30
   let q415 := q66 + q413 + q414
   have q416 := HeckeWeil.Money.payScale 1 1 q415 (q66 + q65 + q414) q53 (@HeckeWeil.Money.payLeft 1 _ _ _ q53 (@HeckeWeil.Money.payRight 1 _ q65 q66 q53 (@HeckeWeil.Money.payLeaf 0 1 q53)))
   have q417 := HeckeWeil.Money.payScale 1 100 q415 (HeckeWeil.Money.scale 200 q6 + q413 + q414) q6 (@HeckeWeil.Money.payLeft 100 _ _ q414 q6 (@HeckeWeil.Money.payLeft 100 q66 _ q413 q6 (@HeckeWeil.Money.payLeaf 100 100 q6)))
   have q419 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q31) _ (HeckeWeil.Money.payLeaf 0 100 q30)
   have q420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q6 + q413) _ q419
   have q421 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q30) _ (HeckeWeil.Money.payLeaf 100 100 q31)
   have q422 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q6 + q413) _ q421
   have q424 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q6 + q413 + (HeckeWeil.Money.scale 200 q31 + HeckeWeil.Money.scale 0 q30))
   have q425 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q6) _ (HeckeWeil.Money.payLeaf 0 1 q53)
   have q426 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q31 + HeckeWeil.Money.scale 0 q30) _ q425
   have q432 := fun (q408 : q65 = q66) (q409 : q30 = q31) (q410 : 0 < q53) (q411 : q6 ≤ q30) => have q418 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q416 q417 (HeckeWeil.Money.weakenEq _ _ q408) :);
     have q423 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q420 q422 (HeckeWeil.Money.weakenEq _ _ q409) :); have q427 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q6 (@HeckeWeil.Money.payLeft 100 q66 _ q65 q6
     (@HeckeWeil.Money.payLeaf 100 100 q6))) (@HeckeWeil.Money.payRight 100 _ q414 _ q30 q419) q411 :); have q431 := (fun (q412 : q31 ≤ 0) => have q428 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q31 _
     (@HeckeWeil.Money.payRight 100 _ _ _ q31 q421) (@HeckeWeil.Money.payZero 100 _) q412) q427 :); have q429 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q424 q426 q410) q428 :);
     have q430 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q418 q423) q429 :); (HeckeWeil.Money.crash _ q430 :) :); (HeckeWeil.Money.refuteLe _ _ q431 :)
   have q433 := HeckeWeil.Money.stepTL _ _ _ q45 (HeckeWeil.Money.flipEq _ _ q48)
   have q434 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _
     (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q5 99))
   have q435 := HeckeWeil.Money.Translate.r_le _ _ _ _ q434 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q436 := HeckeWeil.Money.Translate.yes _ _ q435 (@And.left _ _ (@P_bounds u))
   have q437 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q433) q436
   have q438 := HeckeWeil.Money.DB.mulPP _ _ (scale_pos c.q) q437
   have q439 := HeckeWeil.Money.DB.logPosLe _ _ q433 (HeckeWeil.Money.weakenEq _ _ q48)
   have q440 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q5 50) q436
   have q441 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ (scale_pos c.q)) q440
   have q442 := HeckeWeil.Money.LogConst.powBound 20 1 4096 17991 rfl
   have q443 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
   have q444 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
   have q445 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q446 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q447 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q448 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q446 q447
   have q449 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q445 q448)
   have q450 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q449) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q451 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q450
   have q452 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
   have q453 := HeckeWeil.Money.NormLemma.tr _ _ _ q444 (HeckeWeil.Money.NormLemma.tr _ _ _ q451 q452)
   have q454 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q453
   have q455 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q454
   have q456 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
   have q457 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q53 (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ _ (@HeckeWeil.Money.NormLemma.rr q6) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q6 _)) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q458 := HeckeWeil.Money.NormLemma.tr _ _ _ q457 (HeckeWeil.Money.NormLemma.rpnat q53 1)
   have q459 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q6 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2) q458
   have q460 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 20) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q459)
   have q461 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 21 (L u ^ 2 :)) q460
   have q462 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q455 q456) q461
   have q463 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q2 _)
     (@HeckeWeil.Money.NormLemma.tiass _ q87 q2))) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_mul 0 9 20 0 20 9 rfl)
     (@HeckeWeil.Money.NormLemma.rr _)))
   have q464 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q2 _) q463
   have q465 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.tr _ _ _ q462 q464)
   have q466 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tr _ _ q89 (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q88
     (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tiass q87 q2 _)))
   have q467 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q53 (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ _ (@HeckeWeil.Money.NormLemma.rr q6) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q6 _))
   have q468 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q467
   have q469 := HeckeWeil.Money.NormLemma.tr _ _ _ q468 (HeckeWeil.Money.NormLemma.ticomm q4 q59)
   have q470 := HeckeWeil.Money.NormLemma.tr _ (q4 * (q6 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv q4 (L u)) q469
   have q471 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q465 q466) q470
   have q473 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q477 := fun (q1 : (¬ParamV.P u * (q2 * 0.1 * (21 / L u ^ 2)) ≤ q4 / L u :)) => have q472 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q471 q1) :); have q474 := (HeckeWeil.Money.protectCut _ q407
     (HeckeWeil.Money.protectCut _ q432) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q7 2) HeckeWeil.Money.DB.onePos q18) q50 q438 q439
     (HeckeWeil.Money.DB.rpLog _ _ _ q43 q44) q441 (@HeckeWeil.Money.DB.logPosLe _ q25 (@Real.exp_pos _) q27) q442 q443 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl)
     (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl) (HeckeWeil.Money.LogConst.ratLog 20 9) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q472 (@Real.log_exp _) q473 (Real.log_inv q86)
     (HeckeWeil.Money.DB.powLog q53 2) (Real.log_inv q53) (HeckeWeil.Money.DB.mulScale 99 0 q6) :); have q475 := (HeckeWeil.Money.protectCut _ q63 (HeckeWeil.Money.relax _ _ q474) :);
     (HeckeWeil.Money.badPair _ _ q51 (HeckeWeil.Money.protectCut _ q57 q475) :)
   exact Classical.byContradiction q477)

lemma Transit.dist_bound {x : F (c.day m).bar.Cut}
    (hx : InCap (-(2*C0) - r0) (2*C0) x) :
    dist (warp (see G) (warp (see V) x)) (warp (see V) (warp (see U) x)) ≤ c.mist := by
  rw [dist_comm, ← warp_mul v.bijective a.bijective, ← warp_mul b.bijective v.bijective]
  apply le_of_sq_le_sq _ (by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2
                              let q2 := Real.log (Nat.cast (Param.r u.base))
                              let q3 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                              let q4 := HeckeWeil.Money.scale 1 q3
                              let q5 : ℝ := Nat.cast u.base.t
                              let q6 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                              let q7 := HeckeWeil.Money.scale 0 q2 + q4 + q6
                              have q8 := HeckeWeil.Money.payScale 1 100 q7 (HeckeWeil.Money.scale 100 q2 + q4 + q6) q2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                              have q9 := HeckeWeil.Money.payScale 1 1 q7 (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3 + q6) q3 (@HeckeWeil.Money.payLeft 1 _ _ q6 q3 (@HeckeWeil.Money.payRight 1 q4 _ _ q3
                                (@HeckeWeil.Money.payLeaf 1 1 q3)))
                              have q10 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q2)
                              have q11 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ q5 _ (@HeckeWeil.Money.NormLemma.ticomm q5 _) (@HeckeWeil.Money.relax _ _ (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                              have q12 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                              have q13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q12
                              have q14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3) _ q13
                              have q15 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5) :)
                              have q16 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)) _ q15
                              have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3) _ q16
                              have q18 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q8 q9 q10) (HeckeWeil.Money.payLe _ _ _ _ _ _ q14 q17 q11)
                              have q19 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                              have q20 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                              have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5
                                (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q5)))
                              have q22 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q20 q21) (Param.r_eq u.base)
                              have q23 := HeckeWeil.Money.DB.logPosLe _ _ q19 (HeckeWeil.Money.flipEq _ _ q22)
                              have q24 := HeckeWeil.Money.payLe _ _ _ _ _ _ q17 (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeaf 0 100 q2))) q23
                              let q26 := q3 ^ HeckeWeil.Money.NormLemma.qp 2 99
                              have q30 := fun (q25 : q26 < 0) => have q29 := (fun (q27 : 0 ≤ q3) => have q28 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 2 99) q27 :); (HeckeWeil.Money.absurdLe _ _ q28 q25 :) :);
                                (HeckeWeil.Money.refuteLe _ _ q29 :)
                              let q32 := q26⁻¹
                              have q36 := fun (q31 : q32 < 0) => have q35 := (fun (q33 : 0 ≤ q26) => have q34 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q26) q33 :); (HeckeWeil.Money.absurdLe _ _ q34 q31 :) :);
                                (HeckeWeil.Money.refuteLe _ _ q35 :)
                              let q38 := ParamV.P u * scale c.q
                              have q43 := fun (q37 : q32 * √q38 < 0) (q39 : 0 ≤ √q38) => have q42 := (fun (q40 : 0 ≤ q32) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.mulNN q32 _ q40 q39) q37 :); (HeckeWeil.Money.refuteLe _ _ q42 :)
                              have q44 := HeckeWeil.Money.NormLemma.ticomm (scale c.q) (ParamV.P u)
                              have q45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                              have q46 := HeckeWeil.Money.Translate.rdiv (Nat.cast 3) ((10 ^ 2 : ℝ) :)
                              have q47 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
                              have q48 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
                              have q49 := HeckeWeil.Money.NormLemma.tr _ _ _ q48 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
                              have q50 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q47 q49)
                              have q51 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q50) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
                              have q52 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) q51
                              have q53 := HeckeWeil.Money.NormLemma.qp_mul 2 0 0 99 2 99 rfl
                              have q54 := HeckeWeil.Money.NormLemma.tr _ _ _ q46 (HeckeWeil.Money.NormLemma.tr _ _ _ q52 q53)
                              have q55 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 3 2) q54
                              have q56 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q3 (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (@HeckeWeil.Money.NormLemma.rr q2)
                                (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q2 _)) q55
                              have q57 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.sqrt _ _ q44) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q56)
                              have q58 := HeckeWeil.Money.NormLemma.tr _ _ _ q57 (@HeckeWeil.Money.NormLemma.ticomm _ q32)
                              have q59 := HeckeWeil.Money.Translate.rdiv (√(scale c.q * ParamV.P u)) (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03)
                              have q60 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ (√(scale c.q * ParamV.P u)) (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q2 * 100) 0.03))) _ q59 q58
                              have q61 := HeckeWeil.Money.Translate.r_le _ (mist c) _ _ (HeckeWeil.Money.NormLemma.rr 0) q60
                              have q65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                              have q66 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q65
                              have q67 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                              have q76 := fun (q68 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q69 : HeckeWeil.Money.scale 10000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q71 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q68 :);
                                have q72 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q69 :); have q75 := (fun (q70 : Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q73 := (HeckeWeil.Money.stepTL _ _ _ q72 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q70) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q71 q73) :) :); (HeckeWeil.Money.refuteLe _ _ q75 :)
                              have q77 := HeckeWeil.Money.protectCut _ q76 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                              have q78 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
                                (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                              have q79 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q78
                              have q80 := HeckeWeil.Money.NormLemma.tr _ _ _ q79 (@HeckeWeil.Money.NormLemma.ti1' _)
                              have q81 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q80
                              have q82 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q81) (HeckeWeil.Money.NormLemma.rr q5)
                              have q83 := HeckeWeil.Money.Translate.yes _ _ q82 (Param.t_big u.base)
                              have q84 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q83
                              have q85 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                              have q86 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2 + q4) _ q13
                              have q87 := HeckeWeil.Money.payLt _ _ _ _ _ _ q85 q86 (HeckeWeil.Money.DB.mulPP _ _ q77 q84)
                              have q90 := fun (q1 : ¬0 ≤ mist c) => have q62 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q61 q1) :); have q63 := (HeckeWeil.Money.protectCut _ q43 q62 (Real.sqrt_nonneg q38) :);
                                have q64 := (HeckeWeil.Money.protectCut _ q30 (HeckeWeil.Money.protectCut _ q36 q63) :); have q88 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q66 q67 q64) q87 :);
                                have q89 := (HeckeWeil.Money.stepLT _ _ _ q18 (HeckeWeil.Money.stepLT _ _ _ q24 q88) :); (HeckeWeil.Money.crash _ q89 :)
                              exact Classical.byContradiction q90))
  refine (dist_sq_warp_le_rank (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q3 := HeckeWeil.Money.NormLemma.qp_pos 6599999999999999999999 0
                                    have q4 := HeckeWeil.Money.NormLemma.qp_pos 199999999999999999999 0
                                    have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                    have q6 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                    have q7 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                    have q8 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                    have q9 := HeckeWeil.Money.NormLemma.tr _ _ _ q6 (HeckeWeil.Money.NormLemma.tr _ _ _ q7 q8)
                                    have q10 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q9
                                    have q11 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q10
                                    have q12 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                    have q13 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q11 q12)
                                    have q14 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q13
                                    have q15 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
                                    have q16 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q14 q15)
                                    have q17 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 63) q13)
                                      (@HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl))
                                    have q18 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q16 q17
                                    have q19 := HeckeWeil.Money.NormLemma.qp_add 199999999999999999999 0 6399999999999999999999 0 6599999999999999999999 0 rfl
                                    have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ q18 (HeckeWeil.Money.NormLemma.plboth _ _ _ q19)
                                    have q21 := HeckeWeil.Money.NormLemma.tr _ (-(2 * OfScientific.ofScientific 1 false 20) + -(64 * OfScientific.ofScientific 1 false 20)) _ (HeckeWeil.Money.Translate.rsub (-(2 * C0)) r0) q20
                                    have q22 := HeckeWeil.Money.Translate.r_le _ (2 * C0) _ _ q21 (HeckeWeil.Money.NormLemma.tr _ _ _ q14 q15)
                                    have q26 := fun (q1 : ¬-(2 * C0) - r0 ≤ 2 * C0) => have q23 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q22 q1) :); have q24 := (HeckeWeil.Money.stepLL _ _ _
                                      (HeckeWeil.Money.relax _ _ q4) (HeckeWeil.Money.relax _ _ q23) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.negGt _ q3) q24 :)
                                    exact Classical.byContradiction q26)) hx
    (by exact v.bijective.comp a.bijective) (by exact b.bijective.comp v.bijective)).trans ?_
  refine (mul_le_mul_of_nonneg_left (error_rank v a b h) (by positivity)).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := scale c.q * ParamV.P u
   let q4 := ParamV.P u * scale c.q
   let q5 := HeckeWeil.Money.scale 256000000 (Real.log q4)
   let q6 := Real.log √q4
   let q7 := q5 + HeckeWeil.Money.scale 512000000 q6
   let q8 : ℝ := Nat.cast (Param.r u.base)
   let q9 := Real.log q8
   let q10 := HeckeWeil.Money.NormLemma.qp 99 0 * q9
   let q11 := q10 ^ HeckeWeil.Money.NormLemma.qp 2 99
   let q12 := q11⁻¹
   let q13 := q12 * √q4
   let q14 := Real.log q13
   let q15 := HeckeWeil.Money.scale 512000000 q14
   let q16 := Real.log (q13 ^ 2)
   let q17 := HeckeWeil.Money.scale 256000000 q16
   let q18 := q7 + (q15 + q17)
   let q19 := Real.log q12
   let q20 := Real.log q11
   have q21 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 512000000 q19) _ (HeckeWeil.Money.payLeaf 512000000 512000000 q20)
   have q22 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q21
   let q23 := HeckeWeil.Money.scale 240640000 (Real.log q9)
   let q24 := Real.log q10
   let q25 := HeckeWeil.Money.scale 256000000 q24
   let q26 := HeckeWeil.Money.scale 768000000 (Real.log 1) + (q23 + q25)
   let q27 := HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748593912410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q26
   have q28 := HeckeWeil.Money.payRight _ _ _ q27 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q22)
   let q29 := q10⁻¹
   let q30 := Real.log q29
   let q31 := HeckeWeil.Money.scale 256000000 q30
   let q32 := q29 * q4
   let q33 := HeckeWeil.Money.scale 256000000 (Real.log q32)
   let q34 := HeckeWeil.Money.NormLemma.qp 92479999999999999999999999999999999999999999 0 * q32
   let q35 := Real.log q34
   let q36 := q33 + HeckeWeil.Money.scale 256000000 q35
   let q37 := q31 + q36
   let q38 : ℝ := Nat.cast u.base.t
   let q39 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q38
   let q40 := Real.log q39
   let q41 := Real.log q38
   let q42 := HeckeWeil.Money.scale 240640000 q40 + HeckeWeil.Money.scale 240640000 q41
   let q43 := HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 92479999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 240640000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q42
   let q44 := q37 + q43
   let q45 := q44 + (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q46 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q28)
   have q47 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024000000 q20) _ (HeckeWeil.Money.payLeaf 512000000 512000000 q19)
   have q48 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q47
   have q49 := HeckeWeil.Money.payRight _ _ _ q27 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q48)
   have q50 := HeckeWeil.Money.payLe _ _ _ _ _ _ q46 (HeckeWeil.Money.payLeft _ _ _ q45 _ q49) (@HeckeWeil.Money.flipEq q19 _ (@Real.log_inv q11))
   let q51 := HeckeWeil.Money.scale 1024000000 q19
   let q52 := HeckeWeil.Money.scale 1024000000 q20 + q51
   let q53 := HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q52
   have q54 := HeckeWeil.Money.payRight _ _ _ q53 _ (@HeckeWeil.Money.payRight 512000000 _ _ q7 q14 (@HeckeWeil.Money.payLeft 512000000 _ q15 q17 q14 (@HeckeWeil.Money.payLeaf 0 512000000 q14)))
   have q55 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q54)
   let q56 := HeckeWeil.Money.scale 0 q14
   have q57 := HeckeWeil.Money.payScale 256000000 2 (q27 + (q53 + (q7 + (q56 + q17))) + q45) (q27 + (q53 + q18) + q45) q14 q55
   have q58 := HeckeWeil.Money.payRight _ _ _ q53 _ (@HeckeWeil.Money.payRight 256000000 _ _ q7 q16 (@HeckeWeil.Money.payRight 256000000 q17 _ q56 q16 (@HeckeWeil.Money.payLeaf 256000000 256000000 q16)))
   have q59 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q58)
   have q60 := HeckeWeil.Money.payLe _ _ _ _ _ _ q57 q59 (@HeckeWeil.Money.flipEq q16 _ (@HeckeWeil.Money.DB.powLog q13 2))
   have q61 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 256000000 _ q37 q43 q30 (@HeckeWeil.Money.payLeft 256000000 _ q31 q36 q30
     (@HeckeWeil.Money.payLeaf 0 256000000 q30)))
   let q62 := HeckeWeil.Money.scale 512000000 q16
   let q63 := q56 + q62
   let q64 := q7 + q63
   let q65 := q53 + q64
   have q66 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 768000000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 256000000 _ q25 q23 q24 (@HeckeWeil.Money.payLeaf 0 256000000 q24))
   have q67 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748593912410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q66
   let q68 := HeckeWeil.Money.scale 0 q30
   let q69 := q68 + q36
   let q70 := q69 + q43
   let q71 := q70 + (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q72 := HeckeWeil.Money.payLeft _ _ _ q71 _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q67)
   have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ (q27 + q65) _ q61) (HeckeWeil.Money.payNeg _ _ _ _ q72) (@HeckeWeil.Money.weakenEq q30 _ (@Real.log_inv q10))
   have q74 := HeckeWeil.Money.stepLL _ _ _ q50 (HeckeWeil.Money.stepLL _ _ _ q60 q73)
   let q75 := HeckeWeil.Money.scale 0 q24
   let q76 := q23 + q75
   let q77 := HeckeWeil.Money.scale 768000000 (Real.log 1) + q76
   have q78 := HeckeWeil.Money.payLeaf 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 2406400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q79 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748593912410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q78
   have q80 := HeckeWeil.Money.payLeft _ _ _ q65 _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q79)
   let q81 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748593912410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q77 + q65
   let q82 := q81 + q71
   have q83 := HeckeWeil.Money.payScale 240640000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q82
     (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748593912410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q77 + q65 + q71) 1 (HeckeWeil.Money.payLeft _ _ _ q71 _ q80)
   have q84 := HeckeWeil.Money.payLeaf 240640000 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q85 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748593912410000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q84
   have q86 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1) _ q85
   have q87 := HeckeWeil.Money.payLeft _ _ _ q65 _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q86)
   have q88 := HeckeWeil.Money.payScale 240640000 1 q82 (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 481280000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748593912410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q77 + q65 + q71) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (HeckeWeil.Money.payLeft _ _ _ q71 _ q87)
   have q89 := HeckeWeil.Money.payLe _ _ _ _ _ _ q83 q88 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q90 := HeckeWeil.Money.payLeaf 240640000 240640000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q91 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q90
   have q92 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 5120000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q91
   have q93 := HeckeWeil.Money.payRight _ _ _ q81 _ (HeckeWeil.Money.payRight _ _ _ q70 _ q92)
   have q94 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q71 _ q87) q93 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q95 := HeckeWeil.Money.payLeaf 481280000 286720000 (Real.log 1)
   have q96 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748593912410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q95)
   have q97 := HeckeWeil.Money.payLeft _ _ _ (q70 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q96)
   have q98 := HeckeWeil.Money.payLe _ _ _ _ _ _ q97 (@HeckeWeil.Money.payZero 286720000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
   have q99 := HeckeWeil.Money.stepLL _ _ _ q89 (HeckeWeil.Money.stepLL _ _ _ q94 q98)
   have q100 := HeckeWeil.Money.payLeaf 0 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 92479999999999999999999999999999999999999999 0))
   have q101 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q100
   have q102 := HeckeWeil.Money.payRight _ _ _ q69 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q101)
   have q103 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q102
   let q104 := HeckeWeil.Money.scale 481280000 (Real.log 1) + q76
   let q105 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748593912410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q104 + q65
   have q106 := HeckeWeil.Money.payLeaf 256000000 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))
   have q107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q106
   have q108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q107
   have q109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 5120000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q108
   let q110 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 92479999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 240640000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q42
   let q111 := q69 + q110
   have q112 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q111 _ q109)
   let q113 := q111 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 512000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q114 := q105 + q113
   have q115 := HeckeWeil.Money.payScale 256000000 1 (q105 + (q111 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) q114 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) q112
   have q116 := HeckeWeil.Money.payLeaf 256000000 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 10168283533672447 0))
   have q117 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0))) _ q116
   have q118 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q117
   have q119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 512000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q118
   have q120 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q111 _ q119)
   have q121 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q105 _ q103) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q115 q120) (@HeckeWeil.Money.weakenEq _ _
     (@HeckeWeil.Money.LogConst.splitLog 92479999999999999999999999999999999999999999 9094947017729282379150390624 1 10168283533672447 rfl))
   have q122 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748593912410000 11520000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q122
   have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1) _ q123
   have q125 := HeckeWeil.Money.payLeft _ _ _ q65 _ (HeckeWeil.Money.payLeft _ _ _ q104 _ q124)
   let q126 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748605432410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q104 + q65
   have q127 := HeckeWeil.Money.payScale 256000000 45 q114 (q126 + q113) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q113 _ q125)
   have q128 := HeckeWeil.Money.payLeaf 256000000 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0))
   have q129 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 10168283533672447 0))) _ q128
   have q130 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q129
   have q131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 512000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q130
   have q132 := HeckeWeil.Money.payRight _ _ _ q126 _ (HeckeWeil.Money.payRight _ _ _ q111 _ q131)
   have q133 := HeckeWeil.Money.payLe _ _ _ _ _ _ q120 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q127 q132) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 10168283533672447 1 45 288 rfl))
   have q134 := HeckeWeil.Money.payLeaf 512000000 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
   have q135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q134
   have q136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q135
   have q137 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 5120000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q136
   have q138 := HeckeWeil.Money.payRight _ _ _ q126 _ (HeckeWeil.Money.payRight _ _ _ q111 _ q137)
   let q139 := q111 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q140 := q111 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 5120000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q141 := HeckeWeil.Money.payScale 256000000 2 (q126 + q139) (q126 + q140) (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q138
   have q142 := HeckeWeil.Money.payLeaf 481280000 256000000 (Real.log 1)
   have q143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748605432410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q142)
   have q144 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q143)
   have q145 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 256000000 _ _ q126 _ (@HeckeWeil.Money.payRight 256000000 _ _ q111 _ (@HeckeWeil.Money.payLeft 256000000 _ _ _ _ q108)))
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q141 q144) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 9094947017729282379150390624 95367431640624 2 0 rfl))
   have q146 := HeckeWeil.Money.stepLL _ _ _ q121 (HeckeWeil.Money.stepLL _ _ _ q133 q145)
   have q147 := HeckeWeil.Money.payLeaf 5120000000 5120000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q148 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q147
   have q149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0))) _ q148
   have q150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q149
   let q151 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748605432410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 737280000 (Real.log 1) + q76) + q65
   have q152 := HeckeWeil.Money.payRight _ _ _ q151 _ (HeckeWeil.Money.payRight _ _ _ q111 _ q150)
   let q153 := q111 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q154 := HeckeWeil.Money.payScale 512000000 10 (q151 + q139) (q151 + q153) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q152
   have q155 := HeckeWeil.Money.payLeaf 737280000 512000000 (Real.log 1)
   have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748605432410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q155)
   have q157 := HeckeWeil.Money.payLeft _ _ _ q153 _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q156)
   have q158 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 512000000 q139 q140 _ _ (HeckeWeil.Money.payRight _ _ _ q111 _ q137)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q154 q157) (@HeckeWeil.Money.weakenEq _ _
     (@HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl))
   have q159 := HeckeWeil.Money.payLeaf 9999360000 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q160 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q159
   have q161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0))) _ q160
   have q162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q161
   let q163 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748605432410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1249280000 (Real.log 1) + q76)
   let q164 := q163 + q65
   have q165 := HeckeWeil.Money.payRight _ _ _ q164 _ (HeckeWeil.Money.payRight _ _ _ q111 _ q162)
   let q166 := q111 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q167 := HeckeWeil.Money.payScale 240640000 1 (q164 + q166) (q164 + (q111 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 10240000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q165
   have q168 := HeckeWeil.Money.payLeaf 0 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q168
   have q170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0))) _ q169
   have q171 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q170
   have q172 := HeckeWeil.Money.payRight _ _ _ q164 _ (HeckeWeil.Money.payRight _ _ _ q111 _ q171)
   have q173 := HeckeWeil.Money.payRight _ _ _ q163 _ (@HeckeWeil.Money.payLeft 240640000 q53 _ q64 _ (@HeckeWeil.Money.payLeft 240640000 _ _ q52 _ (@HeckeWeil.Money.payLeaf 240640000 240640000 _)))
   have q174 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q167 q172) (HeckeWeil.Money.payLeft _ _ _ q166 _ q173) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
   let q175 := HeckeWeil.Money.scale 1008640000 (Real.log 1) + q76
   have q176 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748604951130000 481280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q176
   have q178 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1) _ q177
   let q179 := HeckeWeil.Money.scale 481280000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q52
   let q180 := q179 + q64
   have q181 := HeckeWeil.Money.payLeft _ _ _ q180 _ (HeckeWeil.Money.payLeft _ _ _ q175 _ q178)
   let q182 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748604951130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q175
   let q183 := q182 + q180
   have q184 := HeckeWeil.Money.payScale 240640000 2 (q183 + q166) (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748605432410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q175 + q180 + q166) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q166 _ q181)
   have q185 := HeckeWeil.Money.payLeaf 1008640000 240640000 (Real.log 1)
   have q186 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748605432410000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q185)
   have q187 := HeckeWeil.Money.payLeft _ _ _ q166 _ (HeckeWeil.Money.payLeft _ _ _ q180 _ q186)
   have q188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9999360000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q168
   have q189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0))) _ q188
   have q190 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q189
   have q191 := HeckeWeil.Money.payRight _ _ _ q183 _ (HeckeWeil.Money.payRight _ _ _ q111 _ q190)
   have q192 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q184 q187) q191 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q193 := HeckeWeil.Money.payLeft _ _ _ q110 _ (@HeckeWeil.Money.payRight 256000000 _ q36 q68 q35 (@HeckeWeil.Money.payRight 256000000 _ _ q33 q35 (@HeckeWeil.Money.payLeaf 0 256000000 q35)))
   have q194 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q193
   have q195 := HeckeWeil.Money.payLeaf 256000000 256000000 (Real.log q32)
   have q196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q35) _ q195
   have q197 := HeckeWeil.Money.payLeft _ _ _ q43 _ (HeckeWeil.Money.payRight _ _ _ q68 _ q196)
   have q198 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q197
   have q199 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 256000000 _ _ q183 _ (@HeckeWeil.Money.payLeft 256000000 _ _ _ _ (@HeckeWeil.Money.payRight 256000000 q110 q43 _ _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q101))))
     (HeckeWeil.Money.payRight _ _ _ q183 _ q198)
   have q200 := HeckeWeil.Money.Translate.rsub (2 * C0) (-(2 * C0) - r0)
   have q201 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q202 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
   have q203 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
   have q204 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
   have q205 := HeckeWeil.Money.NormLemma.tr _ _ _ q202 (HeckeWeil.Money.NormLemma.tr _ _ _ q203 q204)
   have q206 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q205
   have q207 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q206
   have q208 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
   have q209 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q207 q208)
   have q210 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q209
   have q211 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
   have q212 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 63) q209)
     (@HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl))
   have q213 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q210 q211)
   have q214 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q213 q212
   have q215 := HeckeWeil.Money.NormLemma.qp_add 199999999999999999999 0 6399999999999999999999 0 6599999999999999999999 0 rfl
   have q216 := HeckeWeil.Money.NormLemma.tr _ _ _ q214 (HeckeWeil.Money.NormLemma.plboth _ _ _ q215)
   have q217 := HeckeWeil.Money.NormLemma.tr _ (-(2 * OfScientific.ofScientific 1 false 20) + -(64 * OfScientific.ofScientific 1 false 20)) _ (HeckeWeil.Money.Translate.rsub (-(2 * C0)) r0) q216
   have q218 := HeckeWeil.Money.NormLemma.nene (HeckeWeil.Money.NormLemma.qp 6599999999999999999999 0)
   have q219 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q217) q218
   have q220 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q210 q211) q219
   have q221 := HeckeWeil.Money.NormLemma.qp_add 199999999999999999999 0 6599999999999999999999 0 6799999999999999999999 0 rfl
   have q222 := HeckeWeil.Money.NormLemma.tr _ (2 * OfScientific.ofScientific 1 false 20 + -(-(2 * C0) - r0)) _ q200 (HeckeWeil.Money.NormLemma.tr _ _ _ q220 q221)
   have q223 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q222 (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q224 := HeckeWeil.Money.NormLemma.tr _ _ _ q223 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 1)
     (@HeckeWeil.Money.NormLemma.qp_pow 6799999999999999999999 0 2 46239999999999999999999999999999999999999999 0 rfl))
   have q225 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) q224
   have q226 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q225
   have q227 := HeckeWeil.Money.NormLemma.qp_mul 1 0 46239999999999999999999999999999999999999999 0 92479999999999999999999999999999999999999999 0 rfl
   have q228 := HeckeWeil.Money.NormLemma.ticomm (scale c.q) (ParamV.P u)
   have q229 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q10 (@HeckeWeil.Money.NormLemma.co₂ _ q9 q9 _ _ (@HeckeWeil.Money.NormLemma.rr q9) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q9 _))
   have q230 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q228 q229
   have q231 := HeckeWeil.Money.NormLemma.tr _ _ _ q230 (HeckeWeil.Money.NormLemma.ticomm q4 q29)
   have q232 := HeckeWeil.Money.NormLemma.tr _ (q3 * (q9 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv q3 (L u)) q231
   have q233 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q226 q227) q232
   have q234 := HeckeWeil.Money.Translate.rdiv (Nat.cast 3) ((10 ^ 2 : ℝ) :)
   have q235 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q236 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
   have q237 := HeckeWeil.Money.NormLemma.tr _ _ _ q236 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
   have q238 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q235 q237)
   have q239 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q238) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
   have q240 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) q239
   have q241 := HeckeWeil.Money.NormLemma.qp_mul 2 0 0 99 2 99 rfl
   have q242 := HeckeWeil.Money.NormLemma.tr _ _ _ q234 (HeckeWeil.Money.NormLemma.tr _ _ _ q240 q241)
   have q243 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 3 2) q242
   have q244 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q10 (@HeckeWeil.Money.NormLemma.co₂ _ q9 q9 _ _ (@HeckeWeil.Money.NormLemma.rr q9) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q9 _)) q243
   have q245 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.sqrt _ _ q228) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q244)
   have q246 := HeckeWeil.Money.NormLemma.tr _ _ _ q245 (@HeckeWeil.Money.NormLemma.ticomm _ q12)
   have q247 := HeckeWeil.Money.Translate.rdiv √q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03)
   have q248 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ √q3 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q9 * 100) 0.03))) _ q247 q246
   have q249 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q248 (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q250 := HeckeWeil.Money.NormLemma.tr _ _ _ q249 (HeckeWeil.Money.NormLemma.rpnat q13 1)
   have q251 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ √q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03)) (Nat.cast 2)) _ (HeckeWeil.Money.Translate.rpowN (mist c) 2) q250
   let q258 := q33 + HeckeWeil.Money.scale 0 q35
   have q259 := HeckeWeil.Money.payLeft _ _ _ q258 _ (HeckeWeil.Money.payLeaf 0 256000000 q30)
   have q260 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q259)
   have q261 := HeckeWeil.Money.payRight _ _ _ q179 _ (@HeckeWeil.Money.payLeft 256000000 q7 _ q63 _ (@HeckeWeil.Money.payLeft 256000000 q5 _ _ _ (@HeckeWeil.Money.payLeaf 256000000 256000000 _)))
   let q262 := q31 + q258
   let q263 := q262 + q43 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q264 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payRight _ _ _ q182 _ q261)
   have q265 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q183 _ q260) q264
   have q268 := HeckeWeil.Money.DB.scaleSame 92479999999999999999999999999999999999999999 0 q32
   have q271 := fun (q266 : 0 < q34) => have q270 := (fun (q267 : q32 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np q268 q267) q266 :); (HeckeWeil.Money.refuteLe _ _ q270 :)
   have q274 := HeckeWeil.Money.payRight _ _ _ q179 _ (@HeckeWeil.Money.payLeft 512000000 q7 _ q63 q6 (@HeckeWeil.Money.payRight 512000000 _ _ q5 q6 (@HeckeWeil.Money.payLeaf 512000000 512000000 q6)))
   have q275 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payRight _ _ _ q182 _ q274)
   let q276 := q5 + HeckeWeil.Money.scale 1024000000 q6 + q63
   let q277 := q179 + q276
   have q278 := HeckeWeil.Money.payScale 256000000 2 (q183 + q263) (q182 + q277 + q263) q6 q275
   have q279 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q8 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q8 q8 _ _
     (@HeckeWeil.Money.NormLemma.rr q8) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q8 99))
   have q280 := HeckeWeil.Money.Translate.r_le _ _ _ _ q279 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q281 := HeckeWeil.Money.Translate.yes _ _ q280 (@And.left _ _ (@P_bounds u))
   have q282 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q8 50) q281
   have q283 := HeckeWeil.Money.DB.mulNN _ _ q282 (HeckeWeil.Money.relax _ _ (scale_pos c.q))
   have q284 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.sqrtLog _ q283)
   have q285 := HeckeWeil.Money.payLeaf 240640000 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q286 := HeckeWeil.Money.payLeft _ _ _ q276 _ (HeckeWeil.Money.payLeft _ _ _ q52 _ q285)
   let q287 := HeckeWeil.Money.scale 0 (Real.log q9)
   have q288 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748604951130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1008640000 (Real.log 1) + (q287 + q75))) _ q286
   have q289 := HeckeWeil.Money.payLeaf 0 240640000 (Real.log q9)
   have q290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1008640000 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ q75 _ q289)
   have q291 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748604951130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q290
   have q292 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payLeft _ _ _ q277 _ q291)
   have q293 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q288) q292
   have q294 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1008640000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 240640000 q75 _ q287 q24 (@HeckeWeil.Money.payLeaf 0 240640000 q24))
   have q295 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748604951130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q294
   let q296 := q53 + q276
   have q297 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payLeft _ _ _ q296 _ q295)
   have q302 := fun (q298 : 0 < q29) => have q301 := (fun (q299 : q10 ≤ 0) => have q300 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q10) q299 :); (HeckeWeil.Money.absurdLe _ _ q300 q298 :) :);
     (HeckeWeil.Money.refuteLe _ _ q301 :)
   have q308 := fun (q303 : 0 < q32) (q304 : 0 ≤ q4) => have q307 := (fun (q305 : q29 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q305 q304) q303 :); (HeckeWeil.Money.refuteLe _ _ q307 :)
   let q313 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748604951130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1008640000 (Real.log 1) + (q287 + HeckeWeil.Money.scale 240640000 q24))
   have q314 := HeckeWeil.Money.payRight _ _ _ q313 _ (@HeckeWeil.Money.payLeft 512000000 _ q53 q276 q20 (@HeckeWeil.Money.payRight 512000000 _ q52 _ q20 (@HeckeWeil.Money.payLeft 512000000 _ _ q51 q20
     (HeckeWeil.Money.payLeaf 512000000 512000000 q20))))
   let q315 := HeckeWeil.Money.scale 512000000 q20
   let q316 := HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q315 + q51)
   let q317 := q316 + q276
   let q318 := q313 + q317 + q263
   have q319 := HeckeWeil.Money.payScale 5120000 100 q318 (q313 + q296 + q263) q20 (HeckeWeil.Money.payLeft _ _ _ q263 _ q314)
   have q320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1008640000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 15360000 _ q25 q287 q24 (@HeckeWeil.Money.payLeaf 240640000 15360000 q24))
   have q321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748604951130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q320
   have q322 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payLeft _ _ _ q317 _ q321)
   let q323 := HeckeWeil.Money.scale 1008640000 (Real.log 1) + (q287 + q25)
   let q324 := HeckeWeil.Money.scale 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748604951130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q323
   have q325 := HeckeWeil.Money.payScale 5120000 3 q318 (q324 + q317 + q263) q24 q322
   have q330 := fun (q326 : 0 ≤ q29) => have q329 := (fun (q327 : q10 < 0) => have q328 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame q10) q327 :); (HeckeWeil.Money.absurdLt _ _ q328 q326 :) :);
     (HeckeWeil.Money.refuteLt _ _ q329 :)
   have q333 := HeckeWeil.Money.payRight _ _ _ q324 _ (@HeckeWeil.Money.payLeft 512000000 _ q316 q64 q19 (@HeckeWeil.Money.payRight 512000000 _ _ _ q19 (@HeckeWeil.Money.payRight 512000000 _ q51 q315 q19
     (HeckeWeil.Money.payLeaf 512000000 512000000 q19))))
   have q334 := HeckeWeil.Money.payRight _ _ _ q316 _ (@HeckeWeil.Money.payLeft 512000000 q7 _ q63 q6 (@HeckeWeil.Money.payRight 512000000 _ _ q5 q6 (@HeckeWeil.Money.payLeaf 512000000 512000000 q6)))
   have q335 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payRight _ _ _ q324 _ q334)
   have q336 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q333) q335
   let q337 := HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q315 + HeckeWeil.Money.scale 512000000 q19)
   have q338 := HeckeWeil.Money.payRight _ _ _ q337 _ (@HeckeWeil.Money.payRight 512000000 q63 _ q7 q14 (@HeckeWeil.Money.payLeft 512000000 q56 q15 q62 q14 (@HeckeWeil.Money.payLeaf 0 512000000 q14)))
   have q339 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payRight _ _ _ q324 _ q338)
   have q347 := fun (q342 : 0 < q32) (q343 : 0 ≤ q29) => have q346 := (fun (q344 : q4 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q343 q344) q342 :); (HeckeWeil.Money.refuteLe _ _ q346 :)
   have q352 := HeckeWeil.Money.payLeaf 0 240640000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q353 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 92479999999999999999999999999999999999999999 0))) _ q352
   have q354 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 q40 + HeckeWeil.Money.scale 0 q41) _ q353
   have q355 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q262 _ q354)
   let q356 := q337 + (q7 + (q15 + q62))
   let q357 := q324 + q356
   have q358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 q40) _ (HeckeWeil.Money.payLeaf 0 240640000 q41)
   have q359 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 92479999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 240640000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q358
   have q360 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q262 _ q359)
   have q361 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q357 _ q355) (HeckeWeil.Money.payRight _ _ _ q357 _ q360)
   have q362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q41) _ (HeckeWeil.Money.payLeaf 240640000 240640000 q40)
   have q363 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 92479999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q362
   have q364 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q262 _ q363)
   let q366 := HeckeWeil.Money.scale 1 q10
   let q367 := HeckeWeil.Money.scale 100 q9
   let q369 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q38)
   let q373 := HeckeWeil.Money.scale 0 q10
   let q374 := HeckeWeil.Money.scale 100 q39 + HeckeWeil.Money.scale 100 q369
   let q375 := q367 + q373 + q374
   have q376 := HeckeWeil.Money.payScale 1 1 q375 (q367 + q366 + q374) q10 (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payRight 1 _ q366 q367 q10 (@HeckeWeil.Money.payLeaf 0 1 q10)))
   have q377 := HeckeWeil.Money.payScale 1 100 q375 (HeckeWeil.Money.scale 200 q9 + q373 + q374) q9 (@HeckeWeil.Money.payLeft 100 _ _ q374 q9 (@HeckeWeil.Money.payLeft 100 q367 _ q373 q9 (@HeckeWeil.Money.payLeaf 100 100 q9)))
   have q379 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q39) _ (HeckeWeil.Money.payLeaf 0 100 q369)
   have q380 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q9 + q373) _ q379
   have q381 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q369) _ (HeckeWeil.Money.payLeaf 100 100 q39)
   have q382 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q9 + q373) _ q381
   have q384 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q9 + q373 + (HeckeWeil.Money.scale 200 q39 + HeckeWeil.Money.scale 0 q369))
   have q385 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q9) _ (HeckeWeil.Money.payLeaf 0 1 q10)
   have q386 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q39 + HeckeWeil.Money.scale 0 q369) _ q385
   have q392 := fun (q365 : q366 = q367) (q368 : q369 = q39) (q370 : 0 < q10) (q371 : q9 ≤ q369) => have q378 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q376 q377 (HeckeWeil.Money.weakenEq _ _ q365) :);
     have q383 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q380 q382 (HeckeWeil.Money.weakenEq _ _ q368) :); have q387 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q9 (@HeckeWeil.Money.payLeft 100 q367 _ q366 q9
     (@HeckeWeil.Money.payLeaf 100 100 q9))) (@HeckeWeil.Money.payRight 100 _ q374 _ q369 q379) q371 :); have q391 := (fun (q372 : q39 ≤ 0) => have q388 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q39 _
     (@HeckeWeil.Money.payRight 100 _ _ _ q39 q381) (@HeckeWeil.Money.payZero 100 _) q372) q387 :); have q389 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q384 q386 q370) q388 :);
     have q390 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q378 q383) q389 :); (HeckeWeil.Money.crash _ q390 :) :); (HeckeWeil.Money.refuteLe _ _ q391 :)
   have q393 := HeckeWeil.Money.NormLemma.ticomm q38 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q394 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q395 := HeckeWeil.Money.DB.rpPos _ q38 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q396 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q38 q38
     (HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q38)))
   have q397 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q396
   have q398 := HeckeWeil.Money.Translate.yes _ _ q397 (Param.r_eq u.base)
   have q399 := HeckeWeil.Money.stepTL _ _ _ q395 (HeckeWeil.Money.flipEq _ _ q398)
   have q400 := HeckeWeil.Money.DB.logPosLe _ _ q399 (HeckeWeil.Money.weakenEq _ _ q398)
   have q404 := HeckeWeil.Money.payLeaf 0 16678758399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1
   have q405 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748604951130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q404
   have q406 := HeckeWeil.Money.payLeft _ _ _ q356 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q405)
   let q407 := HeckeWeil.Money.scale 481280000 q40
   let q408 := q262 + (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 92479999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + (q407 + HeckeWeil.Money.scale 0 q41))
   let q409 := q408 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q410 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748604951130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q323 + q356 + q409
   have q411 := HeckeWeil.Money.payScale 2406399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999974855715836 6931 q410 (q357 + q409) 1 (HeckeWeil.Money.payLeft _ _ _ q409 _ q406)
   have q412 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748604951130000 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748557158360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q413 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q412
   have q414 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q413
   have q415 := HeckeWeil.Money.payLeft _ _ _ q356 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q414)
   let q416 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 48127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999497162109490000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q323 + q356 + q409
   have q417 := HeckeWeil.Money.payScale 2406399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999974855715836 10000 q410 q416 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q409 _ q415)
   have q418 := HeckeWeil.Money.payLt _ _ _ _ _ _ q411 q417 HeckeWeil.Money.LogConst.lower
   have q421 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748568678360000 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748593431130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q422 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q421
   have q423 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q422
   have q424 := HeckeWeil.Money.payLeft _ _ _ q356 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q423)
   let q425 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748568678360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q323 + q356 + q409
   have q426 := HeckeWeil.Money.payScale 2406399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999974859343113 10000 q425 q416 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q409 _ q424)
   have q427 := HeckeWeil.Money.payLeaf 0 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1
   have q428 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748568678360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q427
   have q429 := HeckeWeil.Money.payLeft _ _ _ q356 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q428)
   let q430 := HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748568678360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q323 + q356
   let q431 := q430 + q409
   have q432 := HeckeWeil.Money.payScale 2406399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999974859343113 6932 q425 q431 1 (HeckeWeil.Money.payLeft _ _ _ q409 _ q429)
   have q433 := HeckeWeil.Money.payLt _ _ _ _ _ _ q426 q432 HeckeWeil.Money.LogConst.upper
   have q434 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 9999360000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q129
   have q435 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q434
   have q436 := HeckeWeil.Money.payRight _ _ _ q430 _ (HeckeWeil.Money.payRight _ _ _ q408 _ q435)
   let q437 := q408 + (HeckeWeil.Money.scale 481280000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q438 := q430 + q437
   have q439 := HeckeWeil.Money.payScale 62500 4096 q438 q431 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) q436
   have q440 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748568678360000 2092812500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q441 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q440
   have q442 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1) _ q441
   have q443 := HeckeWeil.Money.payLeft _ _ _ q356 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q442)
   let q444 := HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748570771172500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q323
   let q445 := q444 + q356
   have q446 := HeckeWeil.Money.payScale 62500 33485 q438 (q445 + q437) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q437 _ q443)
   have q447 := HeckeWeil.Money.LogConst.powBound 288 1 4096 33485 rfl
   have q448 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 92479999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 240640000 _ _ q407 q41 (HeckeWeil.Money.payLeaf 0 240640000 q41))
   have q449 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q262 _ q448)
   have q450 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q451 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q450
   have q452 := HeckeWeil.Money.NormLemma.tr _ _ _ q451 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q453 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q452
   have q454 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q453) (HeckeWeil.Money.NormLemma.rr q38)
   have q455 := HeckeWeil.Money.Translate.yes _ _ q454 (Param.t_big u.base)
   have q456 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q455
   have q457 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 240640000 _ q437 q445 _ (@HeckeWeil.Money.payRight 240640000 _ _ q408 _ (@HeckeWeil.Money.payLeft 240640000 _ _ _ _ q91)))
     (HeckeWeil.Money.payRight _ _ _ q445 _ q449) q456
   have q458 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q439 q446 q447) q457
   have q459 := HeckeWeil.Money.payRight _ _ _ q337 _ (@HeckeWeil.Money.payRight 256000000 _ _ q7 q16 (@HeckeWeil.Money.payRight 256000000 q17 q62 q15 q16 (@HeckeWeil.Money.payLeaf 256000000 256000000 q16)))
   let q460 := HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 92479999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + (q407 + HeckeWeil.Money.scale 240640000 q41)
   have q461 := HeckeWeil.Money.payLeft _ _ _ (q262 + q460 + (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payRight _ _ _ q444 _ q459)
   have q462 := HeckeWeil.Money.payRight _ _ _ q31 _ (@HeckeWeil.Money.payRight 256000000 _ _ q33 q35 (@HeckeWeil.Money.payLeaf 0 256000000 q35))
   have q463 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q460 _ q462)
   let q464 := q337 + q18
   let q465 := q444 + q464
   have q467 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payRight 240640000 _ q460 q37 q40 (@HeckeWeil.Money.payRight 240640000 q42 _ _ q40
     (@HeckeWeil.Money.payLeft 240640000 _ q407 _ q40 (HeckeWeil.Money.payLeaf 240640000 240640000 q40))))
   have q468 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1008640000 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ q25 _ q289)
   have q469 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748570771172500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q468
   let q470 := q37 + (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 92479999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q42) + (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q471 := HeckeWeil.Money.payLeft _ _ _ q470 _ (HeckeWeil.Money.payLeft _ _ _ q464 _ q469)
   have q475 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q369) _ (HeckeWeil.Money.payLeaf 0 1 q39)
   have q476 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q9) _ q475
   have q477 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q39) _ (HeckeWeil.Money.payLeaf 1 1 q369)
   have q478 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q9) _ q477
   have q483 := fun (q472 : q369 = q39) (q473 : q369 ≤ q9) => have q479 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q476 q478 (HeckeWeil.Money.flipEq _ _ q472) :); have q482 := (fun (q474 : q9 < q39) => have q480 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q369 q9 q478 (@HeckeWeil.Money.payLeft 1 _ _ _ q9 (@HeckeWeil.Money.payLeaf 1 1 q9)) q473) (@HeckeWeil.Money.payLt 0 _ _ _ q9 q39 (@HeckeWeil.Money.payLeft 1 _ _ _ q9
     (@HeckeWeil.Money.payLeaf 1 1 q9)) q476 q474) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q479 q480) :) :); (HeckeWeil.Money.refuteLt _ _ q482 :)
   have q484 := HeckeWeil.Money.DB.logPosLe _ _ q395 (HeckeWeil.Money.flipEq _ _ q398)
   have q485 := HeckeWeil.Money.protectCut _ q483 (HeckeWeil.Money.DB.rpLog _ _ _ q393 q394) q484
   have q488 := HeckeWeil.Money.payLeaf 768000000 240640000 (Real.log 1)
   have q489 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748570771172500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ (q23 + q25) _ q488)
   have q490 := HeckeWeil.Money.payLeft _ _ _ q470 _ (HeckeWeil.Money.payLeft _ _ _ q464 _ q489)
   have q491 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748570771172500 481280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q492 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q491
   have q493 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1) _ q492
   have q494 := HeckeWeil.Money.payLeft _ _ _ q464 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q493)
   let q495 := HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748571252452500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q26 + q464
   have q496 := HeckeWeil.Money.payScale 240640000 2 (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1 + (HeckeWeil.Money.scale 240640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748570771172500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q26 + q464 + q470) (q495 + q470) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q470 _ q494)
   have q497 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payRight 240640000 _ q43 q37 _ (@HeckeWeil.Money.payLeft 240640000 _ _ q42 _ q353))
   have q498 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q496 (HeckeWeil.Money.payRight _ _ _ q495 _ q497)
   have q499 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q505 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q509 := fun (q500 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q501 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q503 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q500 :); have q504 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q501 :); have q508 := (fun (q502 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q506 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q505 q502 :); have q507 := (HeckeWeil.Money.stepTT _ _ _ q503 (HeckeWeil.Money.stepTT _ _ _ q504 q506) :);
     (HeckeWeil.Money.crash _ q507 :) :); (HeckeWeil.Money.refuteLt _ _ q508 :)
   have q510 := HeckeWeil.Money.protectCut _ q509 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q511 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q499 2) HeckeWeil.Money.DB.onePos q510
   have q512 := HeckeWeil.Money.payLeaf 5120000000 4879360000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q513 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q512
   have q514 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0))) _ q513
   have q515 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q514
   have q516 := HeckeWeil.Money.payRight _ _ _ q495 _ (HeckeWeil.Money.payRight _ _ _ q44 _ q515)
   let q517 := q495 + q45
   have q518 := HeckeWeil.Money.payScale 1191250 4096 q517 (q495 + (q44 + (HeckeWeil.Money.scale 240640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 256000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 10168283533672447 0)) + HeckeWeil.Money.scale 256000000 (Real.log (HeckeWeil.Money.NormLemma.qp 288 0)) + (HeckeWeil.Money.scale 9999360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 240640000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q516
   have q519 := HeckeWeil.Money.payLeaf 24063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999748571252452500 22659957500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q520 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q519
   have q521 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16681164799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999825724966459316 1) _ q520
   have q522 := HeckeWeil.Money.payLeft _ _ _ q464 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q521)
   have q523 := HeckeWeil.Money.payScale 1191250 19022 q517 (q27 + q464 + q45) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q45 _ q522)
   have q524 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q525 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q490 q498 q511) (HeckeWeil.Money.payLe _ _ _ _ _ _ q518 q523 q524)
   have q529 := fun (q1 : (¬2 * (2 * C0 - (-(2 * C0) - r0)) ^ 2 * (q3 / L u) ≤ mist c ^ 2 :)) => have q252 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q233 q251) q1 :);
     have q253 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.evenNN q13 1) (HeckeWeil.Money.refuteLe _ _ q252) :); have q254 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q253) :);
     have q255 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q183 _ q194) q199 q254 :); have q256 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q158 q174) (HeckeWeil.Money.stepLL _ _ _ q192 q255) :);
     have q257 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q74 q99) (HeckeWeil.Money.stepLL _ _ _ q146 q256) :); have q272 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q271 q253) :);
     have q273 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q183 _ q198) q265 (HeckeWeil.Money.weakenEq _ _ q272) :); have q309 := (HeckeWeil.Money.protectCut _ q308 (HeckeWeil.Money.protectCut _ q271 q253) q283 :);
     have q310 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q302 q309) :); have q311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q293 q297 (HeckeWeil.Money.flipEq _ _ q310) :); have q312 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q264 q278 q284) q311 :); have q331 := (HeckeWeil.Money.protectCut _ q330 (HeckeWeil.Money.relax _ _ q309) :); have q332 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 2 99 q331) :);
     have q340 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 2 99) (HeckeWeil.Money.protectCut _ q302 q309) :); have q341 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q11) q340 :);
     have q348 := (HeckeWeil.Money.protectCut _ q347 (HeckeWeil.Money.protectCut _ q271 q253) (HeckeWeil.Money.relax _ _ q309) :); have q349 := (HeckeWeil.Money.DB.mulPP _ _ q341 (HeckeWeil.Money.DB.sqrtP _ q348) :);
     have q350 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q349) :); have q351 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q319 q325 q332) (HeckeWeil.Money.payLe _ _ _ _ _ _ q336 q339 q350) :);
     have q401 := (HeckeWeil.Money.protectCut _ q392 (HeckeWeil.Money.DB.mulScale 99 0 q9) (HeckeWeil.Money.DB.rpLog _ _ _ q393 q394) (HeckeWeil.Money.protectCut _ q302 q309) q400 :); have q402 := (HeckeWeil.Money.flipEq _ _
     (HeckeWeil.Money.DB.mulLogP _ _ q401) :); have q403 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q361 (HeckeWeil.Money.payRight _ _ _ q357 _ q364) q402 :); have q419 := (HeckeWeil.Money.stepLT _ _ _ q351
     (HeckeWeil.Money.stepLT _ _ _ q403 q418) :); have q420 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q273 q312) q419 :); have q466 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q461 (HeckeWeil.Money.payRight _ _ _ q465 _ q463)
     (@HeckeWeil.Money.DB.logPosLt _ q34 (@HeckeWeil.Money.DB.evenPos q13 2 q349) (HeckeWeil.Money.refuteLe _ _ q252)) :); have q486 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q39) _ _ _
     (HeckeWeil.Money.Bridge.right q9) q401 q485 :); have q487 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q465 _ q467) q471 q486 :); have q526 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.stepTL _ _ _ q466 q487) q525 :); have q527 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q433 q458) q526 :); have q528 := (HeckeWeil.Money.stepLT _ _ _ q257 (HeckeWeil.Money.stepTT _ _ _ q420 q527) :);
     (HeckeWeil.Money.crash _ q528 :)
   exact Classical.byContradiction q529)

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
